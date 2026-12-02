"""Generate the v1.0.0 tables, native TikZ figures and OEIS b-file offline."""
import argparse
import csv
import gzip
import hashlib
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "certificate"
GENERATED = ROOT / "paper/generated"
CENSUS = CERT / "tree_nodes.csv"
sys.path.insert(0, str(ROOT / "src"))

from verify_certificate import (bellman_rows, fields, integer, read_json, read_manifest,
                                rebuild, require, sequence, witness_ok)
from verify_table import COLUMNS, oeis_prefix

END = 87
PREFIX = 64


def csv_rows(path):
    with path.open(encoding="ascii", newline="") as stream:
        return list(csv.reader(stream, strict=True))


def release_data():
    table = fields(read_json(CERT / "table.json"), ["schema", "rows"], "table")
    require(table["schema"] == "erdos425-table-v1", "wrong table schema")
    rows = sequence(table["rows"], "rows", END)
    mirror = csv_rows(CERT / "table.csv")
    require(len(mirror) == END + 1 and mirror[0] == COLUMNS, "wrong CSV size or header")
    files = read_manifest(CERT / "release_manifest.json")
    require(len(files) == END, "wrong manifest length")
    prefix = oeis_prefix()
    previous = 0
    for n, row in enumerate(rows, 1):
        fields(row, [*COLUMNS, "witness"], f"row {n}")
        require(integer(row["n"], "index") == n, f"nonconsecutive N={n}")
        k = integer(row["value"], "value", 1)
        require(previous <= k <= previous + 1, f"invalid step at N={n}")
        require(witness_ok(n, row["witness"]) and len(row["witness"]) == k,
                f"invalid witness at N={n}")
        name = f"cert_425_N{n}.json"
        require(row["certificate"] == name and row["sha256"] == files[name + ".gz"]["uncompressed_sha256"],
                f"manifest mismatch at N={n}")
        require(mirror[n] == [str(row[key]) for key in COLUMNS], f"CSV mismatch at N={n}")
        require(n > PREFIX or k == prefix[n], f"A400464 prefix mismatch at N={n}")
        previous = k
    return rows, files


def comparison(rows):
    lines = (ROOT / "oeis/A338006.txt").read_text(encoding="ascii").splitlines()
    pairs = [tuple(map(int, line.split())) for line in lines if not line.startswith("#")]
    require([n for n, _ in pairs] == list(range(1, 84)), "invalid A338006 indices")
    require(all(0 < k <= rows[n-1]["value"] for n, k in pairs), "invalid A338006 comparison")
    return dict(pairs)


def count_attachment(path, entry):
    """Count the five node-tag strings in the digest-checked compact v1 JSON."""
    require(path.stat().st_size == entry["compressed_bytes"], f"wrong size of {path.name}")
    with path.open("rb") as stream:
        require(hashlib.file_digest(stream, "sha256").hexdigest() == entry["compressed_sha256"],
                f"wrong compressed digest for {path.name}")
    tags = [b'"x"', b'"d"', b'"p"', b'"v"', b'"c"']
    digest = hashlib.sha256()
    nodes = size = 0
    overlap = b""
    with gzip.open(path, "rb") as stream:
        while block := stream.read(1024 * 1024):
            digest.update(block)
            size += len(block)
            window = overlap + block
            # A three-byte tag may cross the boundary. No tag fits inside the overlap.
            nodes += sum(window.count(tag) for tag in tags)
            overlap = window[-2:]
    require(size == entry["uncompressed_bytes"] and digest.hexdigest() == entry["uncompressed_sha256"],
            f"wrong certificate bytes for {path.name}")
    return nodes


def node_census(rows, files, directory):
    if directory is None:
        records = csv_rows(CENSUS)
        require(len(records) == END + 1 and records[0] == ["n", "nodes", "sha256"],
                "wrong tree census size or header")
    counts = {}
    for row in rows:
        n = row["n"]
        if directory is None:
            index, count, digest = records[n]
            require(index == str(n) and digest == row["sha256"], f"census mismatch at N={n}")
            counts[n] = int(count)
        else:
            name = row["certificate"] + ".gz"
            counts[n] = count_attachment(directory / name, files[name])
        require(counts[n] > 0, f"empty tree at N={n}")
    require(sum(counts.values()) == 47_153_484, "unexpected v1.0.0 node total")
    return counts


def tabular(columns, header, body):
    lines = [r"\begin{tabular}{" + columns + "}", r"\toprule", header + r" \\", r"\midrule"]
    lines.extend(" & ".join(line) + r" \\" for line in body)
    return "\n".join([*lines, r"\bottomrule", r"\end{tabular}"])


def axes(height, yticks):
    lines = [rf"\draw[axis] (0,{height}) -- (0,0) -- (88,0);"]
    for x in [1, 16, 32, 48, 64, 80, 87]:
        lines.append(rf"\draw[axis] ({x},0) -- ++(0,-2pt) node[below,tick] {{{x}}};")
    for y, label in yticks:
        lines.append(rf"\draw[guide] (0,{y}) -- (88,{y});")
        lines.append(rf"\node[left,tick] at (0,{y}) {{{label}}};")
    return lines


def step_figure(values, strong):
    lines = [r"\begin{tikzpicture}[x=1.39mm,y=1.00mm]",
             r"\fill[amber!11] (64.5,0) rectangle (87.5,42);"]
    lines.extend(axes(42, [(i, str(i)) for i in (10, 20, 30, 40)]))
    path = " -| ".join(f"({n},{v})" for n, v in values.items())
    lines.append(r"\draw[teal,line width=1pt] " + path + ";")
    for n in (64, 87):
        lines.append(rf"\fill[teal] ({n},{values[n]}) circle[radius=1.7pt];")
    lines += [r"\node[above right,tick] at (0,42) {$F(N)$};",
              r"\node[below right,tick] at (88,0) {$N$};", r"\end{tikzpicture}", r"\par\smallskip",
              r"\begin{tikzpicture}[x=1.39mm,y=4.1mm]",
              r"\draw[axis] (1,0) -- (88,0);", r"\draw[guide] (1,1) -- (83,1);",
              r"\node[left,tick] at (0,1) {$1$};", r"\node[left,tick] at (0,0) {$0$};"]
    for n, k in strong.items():
        gap = values[n] - k
        lines.append(rf"\fill[amber] ({n},{gap}) circle[radius=1.15pt];")
    lines += [r"\node[above right,tick] at (0,1.65) {$F(N)-\mathrm{A338006}(N)$};",
              r"\node[below right,tick] at (88,0) {$N$};"]
    for n in (1, 16, 32, 48, 64, 83):
        lines.append(rf"\node[below,tick] at ({n},0) {{{n}}};")
    return "\n".join([*lines, r"\end{tikzpicture}"])


def nodes_figure(counts):
    lines = [r"\begin{tikzpicture}[x=1.39mm,y=7.3mm]",
             r"\fill[amber!11] (64.5,0) rectangle (87.5,7);"]
    lines.extend(axes(7, [(i, "$10^" + str(i) + "$") for i in range(8)]))
    points = {n: f"({n},{math.log10(v):.5f})" for n, v in counts.items()}
    lines.append(r"\draw[teal!55,line width=.5pt] " + " -- ".join(points.values()) + ";")
    for n, point in points.items():
        color, size = ("amber", 1.9) if n in (65, 70) else ("teal", 1)
        lines.append(rf"\fill[{color}] {point} circle[radius={size}pt];")
    lines += [r"\node[above right,tick] at (0,7) {Core tree nodes};",
              r"\node[below right,tick] at (88,0) {$N$};", r"\end{tikzpicture}"]
    return "\n".join(lines)


def outputs(rows, files, counts, strong):
    values = {r["n"]: r["value"] for r in rows}
    packed = {r["n"]: files[r["certificate"] + ".gz"]["compressed_bytes"] for r in rows}
    bfile = "".join(f"{n} {k}\n" for n, k in values.items())
    jumps = [n for n in range(PREFIX+1, END+1) if values[n] > values[n-1]]
    peak = max(counts, key=counts.get)
    macros = {"Endpoint": END, "FinalValue": values[END], "PrefixEnd": PREFIX,
              "ExtraTerms": END-PREFIX, "NodeTotal": f"{sum(counts.values()):,}",
              "GzipMiB": f"{sum(packed.values())/2**20:.2f}", "GzipBytes": f"{sum(packed.values()):,}",
              "PeakN": peak, "PeakNodes": f"{counts[peak]:,}", "LateJumps": ", ".join(map(str, jumps)),
              "GapCount": sum(values[n] > k for n, k in strong.items())}
    value_grid = []
    for start in range(1, END+1, 10):
        value_grid.append([str(start), *[str(values.get(n, "")) for n in range(start, start+10)]])
    stats = []
    for n in (6, 65, 70, 85, 87):
        core, ratios, blocks, _ = rebuild(n)
        stats.append(list(map(str, [n, len(core), len(blocks), len(ratios),
                                    f"{len(bellman_rows(blocks)[-1]):,}"])))
    extension = []
    for n in range(PREFIX + 1, END + 1):
        extension.append([str(n), str(values[n]), f"{counts[n]:,}", f"{packed[n]/2**20:.2f}"])
    sample = [[str(n), str(strong[n]), str(values[n]), str(values[n]-strong[n])]
              for n in (65, 70, 75, 80)]
    witnesses = rows[-1]["witness"]
    witness = r" \\ ".join(", ".join(map(str, witnesses[i:i+10])) +
                           ("," if i+10 < len(witnesses) else "") for i in range(0, len(witnesses), 10))
    tex = {
        "macros": "\n".join(rf"\newcommand{{\{key}}}{{{value}}}" for key, value in macros.items()),
        "table_values": tabular(r"r@{\qquad}*{10}{r}", "$s$ & " + " & ".join(map(str, range(10))), value_grid),
        "table_extension": tabular(r"rrrr@{\qquad}rrrr",
                                  r"$N$ & $F$ & Nodes & MiB & $N$ & $F$ & Nodes & MiB",
                                  [left + right for left, right in
                                   zip(extension[:12], extension[12:] + [[""]*4])]),
        "table_states": tabular("rrrrr", r"$N$ & Core size & Outer blocks & Ratio bits & Final masks", stats),
        "table_comparison": tabular("rrrr", r"$N$ & A338006 & $F(N)$ & Difference", sample),
        "table_witness": r"\begin{gathered}" + witness + r"\end{gathered}",
        "fig_values": step_figure(values, strong),
        "fig_nodes": nodes_figure(counts),
    }
    result = {GENERATED / (name + ".tex"): ("% Generated by generate_paper_data.py\n" + body + "\n").encode("ascii")
              for name, body in tex.items()}
    result[ROOT / "oeis/b400464.txt"] = bfile.encode("ascii")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare expected bytes without writing")
    parser.add_argument("--count-from", type=Path, metavar="DIR",
                        help="rebuild the node census from the manifest's gzip attachments")
    args = parser.parse_args()
    rows, files = release_data()
    strong = comparison(rows)
    counts = node_census(rows, files, args.count_from)
    expected = outputs(rows, files, counts, strong)
    if args.count_from:
        census = "n,nodes,sha256\n" + "".join(f"{r['n']},{counts[r['n']]},{r['sha256']}\n" for r in rows)
        expected[CENSUS] = census.encode("ascii")
    stale = []
    for path, payload in expected.items():
        if path.is_file() and path.read_bytes() == payload:
            continue
        if args.check:
            stale.append(path.relative_to(ROOT).as_posix())
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(payload)
    require(not stale, "missing or stale: " + ", ".join(stale))
    print(f"OK {'checked' if args.check else 'generated'}={len(expected)} "
          f"N=1..{END} prefix={PREFIX}/{PREFIX} nodes={sum(counts.values())}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, csv.Error, EOFError) as error:
        sys.exit(f"ERROR: {error}")
