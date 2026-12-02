"""Mine exact #425 witnesses and replayable branch certificates."""
import argparse
import hashlib
import json
import os
import random
import subprocess
import sys
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parent.parent
SCHEMA = "erdos425-v1"


def reduced(a, b):
    d = gcd(a, b)
    return a // d, b // d


def vertices(bits):
    while bits:
        bit = bits & -bits
        bits ^= bit
        yield bit.bit_length() - 1


def bitset(values):
    bits = 0
    for v in values:
        bits |= 1 << v
    return bits


def compatible(values):
    products = {a * b for a, b in combinations(values, 2)}
    return len(products) == len(values) * (len(values) - 1) // 2


def make_problem(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            for j in range(p * p, n + 1, p):
                sieve[j] = 0
    primes = [p for p in range(isqrt(n) + 1, n + 1) if sieve[p]]
    blocks = [list(range(p, n + 1, p)) for p in primes]
    outer = {v for b in blocks for v in b}
    core = [v for v in range(1, n + 1) if v not in outer]
    ratios = Counter()
    for block in [core, *blocks]:
        ratios.update(set(reduced(a, b) for a, b in combinations(block, 2)))
    dictionary = sorted(pair for pair, count in ratios.items() if count > 1)
    rank = {r: 1 << i for i, r in enumerate(dictionary)}

    def options(block):
        for selector in range(1 << len(block)):
            subset = [block[i] for i in vertices(selector)]
            if compatible(subset):
                used = 0
                for a, b in combinations(subset, 2):
                    used |= rank.get(reduced(a, b), 0)
                yield [used, subset]

    outer_data = [{"prime": p, "values": b, "options": list(options(b))}
                  for p, b in zip(primes, blocks)]
    counts = Counter(reduced(a, b) for a, b in combinations(core, 2))
    priorities = sorted(dictionary, key=lambda pair: (-counts[pair], pair))[:2]
    return core, dictionary, rank, priorities, outer_data


def extensions(blocks, width):
    profile = {0: ()}
    for block in blocks:
        opts = {}
        for used, choice in block["options"]:
            if used not in opts or len(opts[used]) < len(choice):
                opts[used] = tuple(choice)
        following = {}
        for occupied, chosen in profile.items():
            for used, option in opts.items():
                if not occupied & used:
                    key = occupied | used
                    if key not in following or len(following[key]) < len(chosen) + len(option):
                        following[key] = chosen + option
        profile = following
    if width <= 19:
        # Subset maxima give the exact suffix score for every forbidden mask.
        values = [()] * (1 << width)
        for key, chosen in profile.items():
            values[key] = chosen
        for index in range(width):
            step = 1 << index
            for base in range(0, len(values), 2 * step):
                for key in range(base, base + step):
                    if len(values[key]) > len(values[key + step]):
                        values[key + step] = values[key]
        full = len(values) - 1
        return lambda used: values[full ^ used]
    cache = {}

    def lookup(used):
        if used not in cache:
            cache[used] = max((v for k, v in profile.items() if not used & k), key=len)
        return cache[used]

    return lookup


def core_collisions(core):
    products = defaultdict(list)
    for a, b in combinations(core, 2):
        products[a * b].append((a, b))
    return sorted((a, b, c, d) for pairs in products.values()
                  for (a, b), (c, d) in combinations(pairs, 2))


class Search:
    def __init__(self, core, rank, priorities, bonus, seed):
        self.core = core
        self.bonus = bonus
        self.best = seed
        self.target = None
        self.pair_lists = [[(a, b, (1 << a) | (1 << b)) for a, b in combinations(core, 2)
                            if reduced(a, b) == r] for r in priorities]
        size = core[-1] + 1
        self.ratios = [[0] * size for _ in range(size)]
        self.links = [[[] for _ in range(size)] for _ in range(size)]
        self.activity = Counter()
        self.edges = []
        self.edges_by_vertex = [[] for _ in range(size)]
        self.edge_index = [0] * size
        for a, b in combinations(core, 2):
            self.ratios[a][b] = self.ratios[b][a] = rank.get(reduced(a, b), 0)
        for index, quad in enumerate(core_collisions(core)):
            ref = -index - 1
            self.activity.update(quad)
            edge = bitset(quad)
            self.edges.append(edge)
            for v in quad:
                self.edges_by_vertex[v].append(edge ^ (1 << v))
                self.edge_index[v] |= 1 << index
            for a, b in combinations(sorted(quad), 2):
                x, y = sorted(set(quad) - {a, b})
                self.links[a][b].append((x, y, (1 << x) | (1 << y), ref))

    def with_vertex(self, chosen, used, v):
        for a in vertices(chosen):
            used |= self.ratios[v][a]
        return chosen | (1 << v), used

    def seed(self, attempts=400, hints=()):
        rng = random.Random(len(self.core))
        order = sorted(self.core, key=self.activity.__getitem__)
        for attempt in range(attempts):
            if attempt:
                rng.shuffle(order)
            if hints and attempt % 2:
                hint = hints[attempt % len(hints)]
                first = {v for v in hint if rng.randrange(5) != 0}
                order.sort(key=lambda v: v not in first)
            chosen, used = 0, 0
            for v in order:
                if all(chosen & edge != edge for edge in self.edges_by_vertex[v]):
                    chosen, used = self.with_vertex(chosen, used, v)
            self.improve(chosen, self.bonus(used))

    def improve(self, chosen, outer):
        if chosen.bit_count() + len(outer) > len(self.best):
            self.best = sorted([*vertices(chosen), *outer])
            if self.target is not None and len(self.best) >= self.target:
                raise TargetReached

    def graph(self, chosen, live, bans):
        links = []
        for a, b in combinations(vertices(chosen), 2):
            links.extend(self.links[a][b])
        links.extend((a, b, (1 << a) | (1 << b), i)
                     for i, (a, b) in enumerate(bans))
        dead = {}
        adjacency = {}
        possible = chosen | live
        for a, b, pair, ref in links:
            if pair & possible != pair:
                continue
            if pair & chosen == pair:
                return ref, dead, adjacency
            if pair & chosen:
                dead[b if (1 << a) & chosen else a] = ref
            else:
                adjacency[(a, b)] = ref
        return None, dead, adjacency

    def cover(self, live, graph):
        adjacency = {v: 0 for v in vertices(live)}
        for a, b in graph:
            if a in adjacency and b in adjacency:
                adjacency[a] |= 1 << b
                adjacency[b] |= 1 << a
        remaining = live
        cliques = []
        while remaining:
            clique = []
            candidates = remaining
            while candidates:
                v = max(vertices(candidates),
                        key=lambda v: ((adjacency[v] & candidates).bit_count(),
                                       (adjacency[v] & remaining).bit_count(),
                                       self.activity[v], -v))
                clique.append(v)
                remaining ^= 1 << v
                candidates &= adjacency[v]
            clique.sort()
            cliques.append(clique)
        return cliques, adjacency

    def tight_cover(self, live, adjacency, budget):
        """Try a bounded exact clique partition when greedy misses the leaf bound."""
        allowance = 180

        def groups(vs, left):
            nonlocal allowance
            if vs.bit_count() <= left:
                return [[v] for v in vertices(vs)]
            if allowance == 0 or left <= 0:
                return None
            allowance -= 1
            v = min(vertices(vs), key=lambda x: (adjacency[x] & vs).bit_count())
            bit = 1 << v
            neighbors = adjacency[v] & vs
            if not neighbors:
                tail = groups(vs ^ bit, left - 1)
                return None if tail is None else [[v], *tail]

            def maximal(candidates, seen, clique):
                if not candidates:
                    if not seen:
                        yield clique
                    return
                while candidates:
                    b = candidates & -candidates
                    candidates ^= b
                    x = b.bit_length() - 1
                    yield from maximal(candidates & adjacency[x], seen & adjacency[x], clique | b)
                    seen |= b

            choices = sorted(maximal(neighbors, 0, bit), key=int.bit_count, reverse=True)
            for clique in choices:
                tail = groups(vs ^ clique, left - 1)
                if tail is not None:
                    return [list(vertices(clique)), *tail]
            return None

        return groups(live, budget)

    def visit(self, chosen, live, used, bans, phase, cursor):
        clash, dead, graph = self.graph(chosen, live, bans)
        if clash is not None:
            return ["x", clash]
        if dead:
            live ^= bitset(dead)
        outer = self.bonus(used)
        self.improve(chosen, outer)
        cliques, adjacency = self.cover(live, graph)
        limit = len(self.best) if self.target is None else self.target - 1
        budget = limit - chosen.bit_count() - len(outer)
        if len(cliques) > budget and 0 < budget < live.bit_count() <= 18 and graph:
            cliques = self.tight_cover(live, adjacency, budget) or cliques
        if len(cliques) <= budget:
            node = ["c", [[clique, [graph[pair] for pair in combinations(clique, 2)]]
                          for clique in cliques]]
        else:
            possible = chosen | live
            while phase < len(self.pair_lists):
                pairs = self.pair_lists[phase]
                while cursor < len(pairs) and pairs[cursor][2] & possible != pairs[cursor][2]:
                    cursor += 1
                if cursor < len(pairs):
                    break
                phase += 1
                cursor = 0
            if phase < len(self.pair_lists):
                a, b, pair = self.pair_lists[phase][cursor]
                yes, used_yes = chosen, used
                for v in vertices(pair & ~chosen):
                    yes, used_yes = self.with_vertex(yes, used_yes, v)
                node = ["p", a, b,
                        self.visit(yes, live & ~pair, used_yes, bans, phase + 1, 0),
                        self.visit(chosen, live, used, bans + ((a, b),), phase, cursor + 1)]
            else:
                allowed = chosen | live
                active = (1 << len(self.edges)) - 1
                for x in self.core:
                    if not allowed & (1 << x):
                        active &= ~self.edge_index[x]
                touched = 0
                for x in vertices(chosen):
                    touched |= self.edge_index[x]

                def impact(v):
                    links = self.edge_index[v] & active
                    return (8 * adjacency[v].bit_count() + 3 * (links & touched).bit_count()
                            + links.bit_count(), self.activity[v])

                v = max(vertices(live), key=impact)
                bit = 1 << v
                yes, used_yes = self.with_vertex(chosen, used, v)
                node = ["v", v, self.visit(yes, live ^ bit, used_yes, bans, phase, cursor),
                        self.visit(chosen, live ^ bit, used, bans, phase, cursor)]
        if dead:
            return ["d", [[v, ref] for v, ref in sorted(dead.items())], node]
        return node


def mine(n, seed=()):
    core, ratios, rank, priorities, blocks = make_problem(n)
    seed = list(seed)
    if sorted(set(seed)) != seed or any(v < 1 or v > n for v in seed) or not compatible(seed):
        raise ValueError("invalid mining seed")
    run = Search(core, rank, priorities, extensions(blocks, len(ratios)), seed)
    run.seed()
    tree = run.visit(0, bitset(core), 0, (), 0, 0)
    return {"schema": SCHEMA, "n": n, "value": len(run.best), "witness": run.best,
            "core": core, "ratios": ratios, "blocks": blocks, "priorities": priorities, "tree": tree}


class TargetReached(Exception):
    """The witness-only search reached the requested cardinality."""


def find_witness(n, target, hints=()):
    core, ratios, rank, priorities, blocks = make_problem(n)
    run = Search(core, rank, priorities, extensions(blocks, len(ratios)), [])
    run.target = target
    try:
        run.seed(attempts=8000, hints=hints)
        run.visit(0, bitset(core), 0, (), 0, 0)
    except TargetReached:
        return run.best[:target]
    return None


def atomic_write(path, content):
    scratch = path.with_name(f".{path.name}.{os.getpid()}.tmp")
    try:
        scratch.write_bytes(content)
        scratch.replace(path)
    finally:
        scratch.unlink(missing_ok=True)


def write_certificate(directory, data):
    path = directory / f"cert_425_N{data['n']}.json"
    # Stage under the canonical name so the standalone verifier checks the binding.
    stage = directory / f".stage-{os.getpid()}"
    stage.mkdir(exist_ok=True)
    staged = stage / path.name
    try:
        staged.write_text(json.dumps(data, separators=(",", ":")) + "\n", encoding="utf-8")
        subprocess.run([sys.executable, "-O", str(ROOT / "src/verify_certificate.py"), str(staged)],
                       check=True)
        staged.replace(path)
    finally:
        staged.unlink(missing_ok=True)
        stage.rmdir()
    return path


def write_table(directory):
    from verify_certificate import load_json

    rows = []
    n = 1
    while (path := directory / f"cert_425_N{n}.json").is_file():
        # Bind the payload and digest to the same bytes even if a file is replaced.
        raw = path.read_bytes()
        data = load_json(raw)
        rows.append({"n": n, "value": data["value"], "witness": data["witness"],
                     "certificate": path.name, "sha256": hashlib.sha256(raw).hexdigest()})
        n += 1
    if rows:
        header = "n,value,certificate,sha256\n"
        lines = [",".join(str(row[k]) for k in ("n", "value", "certificate", "sha256")) + "\n"
                 for row in rows]
        atomic_write(directory / "table.csv", (header + "".join(lines)).encode("ascii"))
        output = json.dumps({"schema": "erdos425-table-v1", "rows": rows}, indent=2) + "\n"
        atomic_write(directory / "table.json", output.encode("ascii"))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, help="mine a single endpoint")
    parser.add_argument("--start", type=int, help="first endpoint in a resumed run")
    parser.add_argument("--end", type=int, help="last endpoint, default 87")
    parser.add_argument("--out", type=Path, default=ROOT / "certificate")
    parser.add_argument("--force", action="store_true", help="recompute existing certificates")
    args = parser.parse_args()
    if args.n is not None and (args.start is not None or args.end is not None):
        parser.error("--n cannot be combined with --start or --end")
    start = args.n if args.n is not None else (args.start if args.start is not None else 1)
    end = args.n if args.n is not None else (args.end if args.end is not None else 87)
    if not 1 <= start <= end:
        parser.error("expected 1 <= start <= end")
    directory = args.out.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    from verify_certificate import verify_file
    try:
        seed = []
        if start > 1 and (previous := directory / f"cert_425_N{start - 1}.json").is_file():
            seed = verify_file(previous, start - 1)[0]["witness"]
        for n in range(start, end + 1):
            path = directory / f"cert_425_N{n}.json"
            if path.is_file() and not args.force:
                data, nodes = verify_file(path, n)
                print(f"RESUME N={n} F={data['value']} nodes={nodes}", flush=True)
            else:
                start_time = perf_counter_ns()
                if path.is_file():
                    try:
                        seed = verify_file(path, n)[0]["witness"]
                    except (OSError, ValueError, RecursionError):
                        # A forced run can repair a damaged checkpoint.
                        pass
                data = mine(n, seed)
                write_certificate(directory, data)
                print(f"MINED N={n} F={data['value']} ms={(perf_counter_ns()-start_time)//1_000_000}",
                      flush=True)
            seed = data["witness"]
        write_table(directory)
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
