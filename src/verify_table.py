"""Replay an exact offline #425 table and its bound certificates."""
import argparse
import csv
import io
import sys
from pathlib import Path

from verify_certificate import (SHA256, fields, integer, read_json, read_manifest, require,
                                sequence, verify_file)

ROOT = Path(__file__).resolve().parent.parent
COLUMNS = ["n", "value", "certificate", "sha256"]


def oeis_prefix():
    lines = (ROOT / "oeis/A400464.txt").read_text(encoding="utf-8").splitlines()
    pairs = [tuple(int(value) for value in line.split()) for line in lines
             if line and not line.startswith("#")]
    require([pair[0] for pair in pairs if len(pair) == 2] == list(range(1, 65))
            and len(pairs) == 64, "invalid pinned OEIS prefix")
    return dict(pairs)


def verify_row_certificate(directory, row, n, manifest):
    path = directory / row["certificate"]
    if manifest is not None or not path.is_file():
        path = path.with_suffix(".json.gz")
    data, nodes = verify_file(path, n, expected_sha256=row["sha256"], manifest=manifest)
    witness = sequence(row["witness"], f"row {n}.witness", row["value"])
    require(data["value"] == row["value"] and data["witness"] == witness
            and all(type(v) is int for v in witness),
            f"table/certificate payload mismatch at N={n}")
    return nodes


def verify_table(directory, expected_max_n=87, check_oeis_prefix=False, manifest_path=None):
    require(expected_max_n > 0, "expected max N must be positive")
    if check_oeis_prefix:
        require(expected_max_n >= 64, "OEIS prefix comparison requires rows 1 through 64")
    prefix = oeis_prefix() if check_oeis_prefix else {}
    manifest = read_manifest(manifest_path) if manifest_path is not None else None
    if manifest is not None:
        require(len(manifest) == expected_max_n, "wrong number of release attachments")
    table = read_json(directory / "table.json")
    fields(table, ["schema", "rows"], "table")
    require(table["schema"] == "erdos425-table-v1", "wrong table schema")
    rows = sequence(table["rows"], "table rows", expected_max_n)
    text = (directory / "table.csv").read_text(encoding="ascii")
    csv_rows = list(csv.reader(io.StringIO(text), strict=True))
    require(len(csv_rows) == expected_max_n + 1 and csv_rows[0] == COLUMNS,
            "wrong CSV header or number of rows")

    previous = 0
    total_nodes = 0
    for n, (row, csv_row) in enumerate(zip(rows, csv_rows[1:]), 1):
        fields(row, [*COLUMNS, "witness"], f"row {n}")
        require(integer(row["n"], f"row {n}.n", 1) == n, f"nonconsecutive row {n}")
        value = integer(row["value"], f"row {n}.value", 1)
        require(previous <= value <= previous + 1, f"impossible value step at N={n}")
        previous = value
        require(row["certificate"] == f"cert_425_N{n}.json", f"wrong certificate name at N={n}")
        digest = row["sha256"]
        require(type(digest) is str and SHA256.fullmatch(digest),
                f"invalid digest at N={n}")
        require(csv_row == [str(row[key]) for key in COLUMNS], f"CSV/JSON mismatch at N={n}")
        total_nodes += verify_row_certificate(directory, row, n, manifest)
        if n in prefix:
            require(prefix[n] == value, f"A400464 mismatch at N={n}")
    return previous, total_nodes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=ROOT / "certificate")
    parser.add_argument("--expected-max-n", type=int, default=87)
    parser.add_argument("--check-oeis-prefix", action="store_true")
    parser.add_argument("--manifest", type=Path, help="validate every gzip release attachment")
    args = parser.parse_args()
    try:
        value, nodes = verify_table(args.directory, args.expected_max_n, args.check_oeis_prefix,
                                    args.manifest)
    except (ValueError, csv.Error, OSError, RecursionError) as exc:
        print(f"INVALID: {exc}", file=sys.stderr)
        return 1
    print(f"OK N=1..{args.expected_max_n} F({args.expected_max_n})={value} nodes={nodes}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
