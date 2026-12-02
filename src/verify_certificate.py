"""Independent exact replay for Erdős #425 certificates."""
import argparse
import gzip
import hashlib
import io
import json
import re
import sys
import zlib
from collections import Counter, defaultdict
from contextlib import ExitStack
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parent.parent
SCHEMA = "erdos425-v1"
CERT_NAME = re.compile(r"cert_425_N([1-9][0-9]*)\.json(?:\.gz)?")
SHA256 = re.compile(r"[0-9a-f]{64}")
MANIFEST_SCHEMA = "erdos425-release-v1"


class Invalid(ValueError):
    """The input is not a valid certificate."""


def require(condition, message):
    if not condition:
        raise Invalid(message)


def integer(value, where, minimum=0):
    require(type(value) is int and value >= minimum, f"{where}: invalid integer")
    return value


def sequence(value, where, size=None):
    require(type(value) is list and (size is None or len(value) == size),
            f"{where}: invalid array")
    return value


def fields(value, keys, where):
    require(type(value) is dict and value.keys() == set(keys), f"{where}: wrong keys")
    return value


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        require(key not in obj, f"duplicate JSON key: {key}")
        obj[key] = value
    return obj


def reject_number(value):
    raise Invalid(f"non-integer JSON number: {value}")


def load_json(raw):
    return json.loads(raw, object_pairs_hook=unique_object,
                      parse_float=reject_number, parse_constant=reject_number)


class DigestReader(io.RawIOBase):
    """Measure the exact bytes consumed by a binary reader."""

    def __init__(self, source, label, sha256=None, size=None):
        super().__init__()
        self.source = source
        self.label = label
        self.sha256 = sha256
        self.size = size
        self.digest = hashlib.sha256() if sha256 is not None else None
        self.count = 0

    def readable(self):
        return True

    def readinto(self, buffer):
        count = self.source.readinto(buffer)
        self.count += count
        if self.size is not None:
            require(self.count <= self.size, f"{self.label} length mismatch")
        if self.digest is not None:
            self.digest.update(memoryview(buffer)[:count])
        return count

    def check(self):
        if self.size is not None:
            require(self.count == self.size, f"{self.label} length mismatch")
        if self.digest is not None:
            require(self.digest.hexdigest() == self.sha256, f"{self.label} digest mismatch")


def read_json(path, *, expected_sha256=None, release_entry=None):
    """Read plain or gzip JSON, validating the streams before parsing the text."""
    try:
        with ExitStack() as stack:
            binary = stack.enter_context(path.open("rb"))
            compressed = None
            size = None
            if release_entry is not None:
                require(path.name == release_entry["filename"], "release filename mismatch")
                sha256 = release_entry["uncompressed_sha256"]
                require(expected_sha256 is None or expected_sha256 == sha256,
                        f"table/release digest mismatch for {path.name}")
                expected_sha256 = sha256
                size = release_entry["uncompressed_bytes"]
                compressed = DigestReader(binary, f"{path.name} compressed",
                                          release_entry["compressed_sha256"],
                                          release_entry["compressed_bytes"])
                binary = stack.enter_context(io.BufferedReader(compressed))
            if path.suffix == ".gz":
                binary = stack.enter_context(gzip.GzipFile(fileobj=binary, mode="rb"))
            payload = DigestReader(binary, f"{path.name} certificate", expected_sha256, size)
            binary = stack.enter_context(io.BufferedReader(payload))
            encoding = json.detect_encoding(binary.peek(4)[:4])
            source = stack.enter_context(io.TextIOWrapper(binary, encoding=encoding,
                                                         errors="surrogatepass", newline=""))
            decoded = source.read()
            if compressed is not None:
                compressed.check()
            payload.check()
    except (EOFError, gzip.BadGzipFile, zlib.error) as exc:
        raise Invalid(f"invalid gzip stream {path.name}: {exc}") from exc
    return load_json(decoded)


def read_manifest(path):
    manifest = fields(read_json(path), ["schema", "files"], "release manifest")
    require(manifest["schema"] == MANIFEST_SCHEMA, "wrong release manifest schema")
    entries = {}
    for n, entry in enumerate(sequence(manifest["files"], "release files"), 1):
        where = f"release entry {n}"
        fields(entry, ["filename", "compressed_sha256", "compressed_bytes",
                       "uncompressed_sha256", "uncompressed_bytes"], where)
        filename = f"cert_425_N{n}.json.gz"
        require(entry["filename"] == filename, f"{where}: wrong filename")
        for kind in ("compressed", "uncompressed"):
            digest = entry[f"{kind}_sha256"]
            require(type(digest) is str and SHA256.fullmatch(digest),
                    f"{where}: invalid {kind} digest")
            integer(entry[f"{kind}_bytes"], f"{where}.{kind}_bytes", 1)
        entries[filename] = entry
    require(entries, "empty release manifest")
    return entries


def mask(values):
    return sum(1 << value for value in values)


def members(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def ratio(a, b):
    factor = gcd(a, b)
    return a // factor, b // factor


def strict_products(values):
    return [a * b for a, b in combinations(values, 2)]


def witness_ok(n, values):
    if type(values) is not list or any(type(v) is not int for v in values):
        return False
    if any(not 1 <= v <= n for v in values) or sorted(set(values)) != values:
        return False
    products = strict_products(values)
    return len(products) == len(set(products))


def partition(n):
    groups = [(p, list(range(p, n + 1, p))) for p in range(isqrt(n) + 1, n + 1)
              if p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))]
    outer = set(value for _, block in groups for value in block)
    return [(1, sorted(set(range(1, n + 1)) - outer)), *groups]


def rebuild(n):
    groups = partition(n)
    counts = Counter()
    for _, values in groups:
        counts.update({ratio(a, b) for a, b in combinations(values, 2)})
    ratios = sorted(pair for pair, count in counts.items() if count >= 2)
    ratio_bit = {pair: 1 << index for index, pair in enumerate(ratios)}
    outer = []
    for prime, values in groups[1:]:
        options = []
        for selector in range(1 << len(values)):
            subset = [v for i, v in enumerate(values) if selector & (1 << i)]
            if witness_ok(n, subset):
                options.append([occupancy(subset, ratio_bit), subset])
        outer.append({"prime": prime, "values": values, "options": options})
    # Ties use the ratio's index in the sorted bit dictionary.
    core = groups[0][1]
    frequency = Counter(ratio(a, b) for a, b in combinations(core, 2))
    priorities = sorted(ratios, key=lambda p: (-frequency[p], p))[:2]
    return core, ratios, outer, priorities


def occupancy(values, ratio_bit):
    out = 0
    for a, b in combinations(values, 2):
        out |= ratio_bit.get(ratio(a, b), 0)
    return out


def bellman_rows(blocks):
    """Forward exact occupied-mask maxima, including the empty prefix."""
    rows = [{0: 0}]
    for block in blocks:
        weights = {}
        for used, chosen in block["options"]:
            weights[used] = max(weights.get(used, 0), len(chosen))
        out = {}
        for occupied, score in rows[-1].items():
            for used, weight in weights.items():
                if occupied & used == 0:
                    union = occupied | used
                    out[union] = max(out.get(union, 0), score + weight)
        rows.append(out)
    return rows


def same_data(actual, expected, where):
    # Exact type matching matters because JSON true compares equal to integer 1.
    require(type(actual) is type(expected), f"{where}: wrong type")
    if type(expected) is dict:
        fields(actual, expected, where)
        for key in expected:
            same_data(actual[key], expected[key], f"{where}.{key}")
    elif type(expected) is list:
        sequence(actual, where, len(expected))
        for i, item in enumerate(expected):
            same_data(actual[i], item, f"{where}[{i}]")
    else:
        require(actual == expected, f"{where}: unexpected value")


def collision_pairs(core):
    buckets = defaultdict(list)
    for a, b in combinations(core, 2):
        buckets[a * b].append((a, b))
    return sorted([a, b, c, d] for pairs in buckets.values()
                  for (a, b), (c, d) in combinations(pairs, 2))


def verify_tree(tree, core, ratios, priorities, blocks, limit):
    core_mask = mask(core)
    pair_bits = [{mask((a, b)): (a, b) for a, b in combinations(core, 2)
                  if ratio(a, b) == pair} for pair in priorities]
    ordered_pairs = [list(pairs) for pairs in pair_bits]
    edges = [mask(quad) for quad in collision_pairs(core)]
    ratio_bits = {pair: 1 << i for i, pair in enumerate(ratios)}
    rows = bellman_rows(blocks)
    cache = {}
    nodes = 0

    def collision(ref, chosen):
        if ref < 0:
            index = -ref - 1
            require(index < len(edges) and edges[index] & chosen == edges[index],
                    "collision witness does not fit the forced vertices")
        else:
            require(False, "invalid collision witness")

    def visit(node, chosen, live, bans, phase, cursor):
        nonlocal nodes
        sequence(node, "node")
        require(node and type(node[0]) is str, "invalid node tag")
        nodes += 1
        tag = node[0]

        def conflict(ref, available):
            require(type(ref) is int, "invalid collision reference")
            if ref < 0:
                collision(ref, available)
            else:
                require(ref < len(bans) and bans[ref] & available == bans[ref],
                        "pair ban witness does not fit the forced vertices")

        if tag == "x":
            sequence(node, tag, 2)
            conflict(node[1], chosen)
            return
        if tag == "d":
            sequence(node, tag, 3)
            removed = 0
            for entry in sequence(node[1], "deletions"):
                vertex, ref = sequence(entry, "deletion", 2)
                integer(vertex, "vertex", 1)
                require(vertex <= core[-1], "deletion vertex out of range")
                bit = 1 << vertex
                require(live & bit and not removed & bit, "invalid deletion vertex")
                conflict(ref, chosen | bit)
                removed |= bit
            require(removed, "empty deletion")
            visit(node[2], chosen, live ^ removed, bans, phase, cursor)
            return
        if tag == "c":
            sequence(node, tag, 2)
            covered = 0
            cliques = sequence(node[1], "cliques")
            for entry in cliques:
                values, refs = sequence(entry, "clique", 2)
                sequence(values, "clique vertices")
                require(values and all(type(v) is int and 1 <= v <= core[-1]
                                       for v in values), "invalid clique vertices")
                for vertex in values:
                    bit = 1 << vertex
                    require(live & bit and not covered & bit, "cliques overlap or leave the pool")
                    covered |= bit
                pairs = list(combinations(values, 2))
                sequence(refs, "clique witnesses", len(pairs))
                for (a, b), ref in zip(pairs, refs):
                    conflict(ref, chosen | (1 << a) | (1 << b))
            require(covered == live, "cliques omit a live vertex")
            used = occupancy(list(members(chosen)), ratio_bits)
            if used not in cache:
                cache[used] = max(score for occupied, score in rows[-1].items()
                                  if occupied & used == 0)
            require(chosen.bit_count() + len(cliques) + cache[used] <= limit,
                    "cover/Bellman bound exceeds the claimed upper bound")
            return
        # Implicitly pass ratios when every remaining candidate is impossible.
        possible = chosen | live
        while phase < len(ordered_pairs):
            pairs = ordered_pairs[phase]
            while cursor < len(pairs) and pairs[cursor] & possible != pairs[cursor]:
                cursor += 1
            if cursor < len(pairs):
                break
            phase += 1
            cursor = 0
        if tag == "p":
            sequence(node, tag, 5)
            a, b = integer(node[1], "pair first", 1), integer(node[2], "pair second", 1)
            require(phase < len(ordered_pairs) and
                    (a, b) == pair_bits[phase][ordered_pairs[phase][cursor]],
                    "wrong first-pair branch")
            pair = (1 << a) | (1 << b)
            visit(node[3], chosen | pair, live & ~pair, bans, phase + 1, 0)
            visit(node[4], chosen, live, bans + (pair,), phase, cursor + 1)
        elif tag == "v":
            sequence(node, tag, 4)
            vertex = integer(node[1], "vertex", 1)
            require(phase == len(ordered_pairs) and vertex <= core[-1] and
                    live & (1 << vertex), "invalid element branch")
            bit = 1 << vertex
            visit(node[2], chosen | bit, live ^ bit, bans, phase, cursor)
            visit(node[3], chosen, live ^ bit, bans, phase, cursor)
        else:
            raise Invalid(f"unknown node tag: {tag}")

    visit(tree, 0, core_mask, (), 0, 0)
    return nodes


def verify(data, expected_n=None):
    fields(data, ["schema", "n", "value", "witness", "core", "ratios", "blocks",
                  "priorities", "tree"], "certificate")
    require(data["schema"] == SCHEMA, "wrong certificate schema")
    n = integer(data["n"], "n", 1)
    value = integer(data["value"], "value", 1)
    require(expected_n is None or expected_n == n, "certificate N mismatch")
    require(witness_ok(n, data["witness"]) and len(data["witness"]) == value,
            "invalid lower-bound witness")
    core, ratios, blocks, priorities = rebuild(n)
    same_data(data["core"], core, "core")
    same_data(data["ratios"], [list(pair) for pair in ratios], "ratios")
    same_data(data["blocks"], blocks, "blocks")
    same_data(data["priorities"], [list(pair) for pair in priorities], "priorities")
    return verify_tree(data["tree"], core, ratios, priorities, blocks, value)


def verify_file(path, expected_n=None, *, expected_sha256=None, manifest=None):
    match = CERT_NAME.fullmatch(path.name)
    require(match is not None, "invalid certificate filename")
    name_n = int(match[1])
    require(expected_n is None or expected_n == name_n, "filename N mismatch")
    entry = None
    if manifest is not None:
        require(path.name in manifest, f"release manifest missing {path.name}")
        entry = manifest[path.name]
    payload = read_json(path, expected_sha256=expected_sha256, release_entry=entry)
    return payload, verify(payload, name_n)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--expected-n", type=int)
    parser.add_argument("--manifest", type=Path, help="validate the gzip release attachment")
    args = parser.parse_args()
    start = perf_counter_ns()
    try:
        manifest = read_manifest(args.manifest) if args.manifest is not None else None
        data, nodes = verify_file(args.certificate, args.expected_n, manifest=manifest)
    except (ValueError, OSError, RecursionError) as exc:
        print(f"INVALID: {exc}", file=sys.stderr)
        return 1
    elapsed = (perf_counter_ns() - start) // 1_000_000
    print(f"OK N={data['n']} F={data['value']} nodes={nodes} verify_ms={elapsed}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
