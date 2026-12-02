"""Audit repository Lean sources and kernel dependencies of exported theorems."""
import argparse
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide|extern|implemented_by|Mathlib)\b")
DIRECTIVE = re.compile(r"^\s*#print axioms ([\w.]+)\s*$")
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")
SIGNATURE = re.compile(r"^([\w.]+) : (.+)$")
EXACT_ENDPOINTS = {
    "Erdos425.N65.exact_value": (65, 32),
    "Erdos425.N70.Derived65.exact_value": (65, 32),
    "Erdos425.N70.Derived66.exact_value": (66, 32),
    "Erdos425.N70.Derived67.exact_value": (67, 33),
    "Erdos425.N70.Derived68.exact_value": (68, 33),
    "Erdos425.N70.Derived69.exact_value": (69, 33),
    "Erdos425.N70.exact_value": (70, 33),
    "Erdos425.N70.Derived71.exact_value": (71, 34),
    "Erdos425.N70.Derived72.exact_value": (72, 35),
    "Erdos425.N70.Derived73.exact_value": (73, 36),
}


def lake_path():
    configured = os.environ.get("LAKE")
    if configured:
        return configured
    candidate = Path.home() / ".elan/bin" / ("lake.exe" if os.name == "nt" else "lake")
    return str(candidate) if candidate.is_file() else shutil.which("lake") or "lake"


def scan(lean_dir):
    for path in sorted(lean_dir.rglob("*.lean")):
        if ".lake" in path.relative_to(lean_dir).parts:
            continue
        for line_number, line in enumerate(path.read_text(encoding="utf-8-sig").splitlines(), 1):
            if match := FORBIDDEN.search(line):
                raise ValueError(f"{path}:{line_number}: forbidden token {match[0]}")


def check_output(output, targets, required_exact=None):
    required_exact = required_exact or {}
    found = {}
    signatures = set()
    for line in output.splitlines():
        line = line.strip()
        signature = SIGNATURE.fullmatch(line)
        if signature and signature[1] in required_exact:
            name, actual = signature.groups()
            n, k = required_exact[name]
            if name in signatures or actual != f"Erdos425.Exact {n} {k}":
                raise ValueError(f"{name}: expected one signature Exact {n} {k}, got {actual}")
            signatures.add(name)
            continue
        match = REPORT.fullmatch(line)
        if not match:
            raise ValueError(f"unexpected Lean audit output: {line}")
        name, dependency_text = match.groups()
        if name in found:
            raise ValueError(f"duplicate audit report for {name}")
        dependencies = set(dependency_text.split(", ")) if dependency_text else set()
        if unexpected := dependencies - ALLOWED:
            raise ValueError(f"{name}: disallowed dependencies {sorted(unexpected)}")
        found[name] = dependencies
    if not targets or set(targets) != found.keys() or len(targets) != len(found):
        raise ValueError(f"missing or unexpected reports: expected {targets}, got {sorted(found)}")
    if missing := required_exact.keys() - (signatures & found.keys()):
        raise ValueError(f"missing exact endpoint reports: {', '.join(sorted(missing))}")
    return found


def audit(lean_dir, filename="audit_axioms.lean", *, required_exact=EXACT_ENDPOINTS):
    scan(lean_dir)
    source = (lean_dir / filename).read_text(encoding="utf-8-sig")
    targets = []
    for line in source.splitlines():
        if match := DIRECTIVE.fullmatch(line):
            targets.append(match[1])
    if missing := required_exact.keys() - set(targets):
        raise ValueError(f"missing exact endpoint directives: {', '.join(sorted(missing))}")
    source += "\nset_option pp.fullNames true\n"
    source += "".join(f"#check @{name}\n" for name in required_exact)
    result = subprocess.run([lake_path(), "env", "lean", "--stdin"], cwd=lean_dir, input=source,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
    if result.returncode:
        raise ValueError(result.stdout.rstrip())
    return check_output(result.stdout, targets, required_exact)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-dir", type=Path, default=ROOT / "lean")
    parser.add_argument("--file", default="audit_axioms.lean")
    args = parser.parse_args()
    try:
        checked = audit(args.lean_dir.resolve(), args.file)
    except (OSError, ValueError) as exc:
        print(f"INVALID: {exc}", file=sys.stderr)
        return 1
    for name, dependencies in checked.items():
        signature = ""
        if name in EXACT_ENDPOINTS:
            n, k = EXACT_ENDPOINTS[name]
            signature = f" : Exact {n} {k}"
        print(f"{name}{signature} [{', '.join(sorted(dependencies))}]")
    endpoint_count = len({n for n, _ in EXACT_ENDPOINTS.values()})
    print(f"OK audited={len(checked)} exact_endpoints={endpoint_count} "
          f"exact_theorems={len(EXACT_ENDPOINTS)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
