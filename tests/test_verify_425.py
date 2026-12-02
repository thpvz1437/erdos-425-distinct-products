"""Regression and tamper cases for the independent #425 replay."""
import copy
import gzip
import json
import shutil
import subprocess
import sys
import unittest
import uuid
from contextlib import contextmanager
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from check_lean_axioms import ALLOWED, audit, check_output, lake_path, scan
from gen_lean import generate
from mine_425 import mine, write_table
from pack_release import pack_release
from verify_certificate import Invalid, load_json, read_json, verify, verify_file, witness_ok
from verify_table import oeis_prefix, verify_table


@contextmanager
def workspace():
    directory = ROOT / f".test-425-{uuid.uuid4().hex}"
    directory.mkdir()
    try:
        yield directory
    finally:
        resolved = directory.resolve()
        if not resolved.is_relative_to(ROOT) or resolved == ROOT:
            raise RuntimeError(f"temporary directory outside workspace: {resolved}")
        shutil.rmtree(resolved)


def direct_optimum(n):
    """Enumerate subsets directly and maintain strict products incrementally."""
    best = 0

    def visit(remaining, chosen, products):
        nonlocal best
        best = max(best, len(chosen))
        if len(chosen) + remaining <= best:
            return
        new = {remaining * v for v in chosen}
        if not products & new:
            visit(remaining - 1, [*chosen, remaining], products | new)
        visit(remaining - 1, chosen, products)

    visit(n, [], set())
    return best


def tree_nodes(node):
    yield node
    tag = node[0]
    for index in {"d": (2,), "p": (3, 4), "v": (2, 3)}.get(tag, ()):
        yield from tree_nodes(node[index])


def dump(path, payload):
    path.write_text(json.dumps(payload) + "\n", encoding="utf-8")
    return path


class GzipReplayTests(unittest.TestCase):
    @contextmanager
    def packed_table(self):
        with workspace() as directory:
            source = directory / "certificate"
            source.mkdir()
            for n in range(1, 4):
                dump(source / f"cert_425_N{n}.json", mine(n))
            write_table(source)
            release = directory / "release"
            manifest = pack_release(source, release, 3)
            for name in ("table.json", "table.csv"):
                shutil.copyfile(source / name, release / name)
            yield source, release, manifest

    def test_gzip_only_table_replays_and_packing_is_deterministic(self):
        with self.packed_table() as (source, release, manifest):
            expected = verify_table(source, 3)
            self.assertEqual(verify_table(release, 3), expected)
            self.assertEqual(verify_table(release, 3, manifest_path=manifest), expected)
            process = subprocess.run(
                [sys.executable, "-O", str(ROOT / "src/verify_table.py"), "--directory",
                 str(release), "--expected-max-n", "3", "--manifest", str(manifest)],
                capture_output=True, text=True, check=True)
            self.assertIn("OK N=1..3 F(3)=3", process.stdout)
            lean = release.with_name("lean")
            options = {"parts": 1}
            cert = "cert_425_N3.json"
            artifacts = generate([source / cert], lean, **options)
            self.assertEqual(generate([release / (cert + ".gz")], lean, check=True,
                                      manifest_path=manifest, **options), artifacts)
            original_manifest = manifest.read_bytes()
            second_release = release.with_name("second-release")
            self.assertEqual(pack_release(source, second_release, 3).read_bytes(), original_manifest)
            for path in release.glob("*.json.gz"):
                compressed = path.read_bytes()
                self.assertEqual(compressed, (second_release / path.name).read_bytes())
                self.assertEqual(compressed[:9], b"\x1f\x8b\x08\x00\x00\x00\x00\x00\x00")
                self.assertEqual(gzip.decompress(compressed), (source / path.stem).read_bytes())

    def test_truncated_gzip_is_rejected(self):
        with self.packed_table() as (_, release, _):
            path = release / "cert_425_N1.json.gz"
            path.write_bytes(path.read_bytes()[:-4])
            with self.assertRaisesRegex(Invalid, "invalid gzip stream.*end-of-stream"):
                verify_file(path)

    def test_gzip_crc_error_is_rejected(self):
        with self.packed_table() as (_, release, _):
            path = release / "cert_425_N1.json.gz"
            compressed = bytearray(path.read_bytes())
            compressed[-8] ^= 1
            path.write_bytes(compressed)
            with self.assertRaisesRegex(Invalid, "invalid gzip stream.*CRC"):
                verify_file(path)

    def test_gzip_hash_and_length_mismatches_are_rejected(self):
        with self.packed_table() as (source, release, manifest):
            for kind, message in (("compressed", "compressed"), ("uncompressed", "certificate")):
                for difference in (-1, 1):
                    with self.subTest(kind=kind, difference=difference):
                        edited = read_json(manifest)
                        edited["files"][0][f"{kind}_bytes"] += difference
                        invalid = dump(manifest.with_name("incorrect.json"), edited)
                        with self.assertRaisesRegex(Invalid, f"{message} length mismatch"):
                            verify_table(release, 3, manifest_path=invalid)
            for kind, message in (("compressed", "compressed"), ("uncompressed", "certificate")):
                with self.subTest(kind=kind):
                    edited = read_json(manifest)
                    edited["files"][0][f"{kind}_sha256"] = "0" * 64
                    invalid = dump(manifest.with_name("incorrect.json"), edited)
                    path = release / "cert_425_N1.json.gz"
                    process = subprocess.run(
                        [sys.executable, "-O", str(ROOT / "src/verify_certificate.py"), str(path),
                         "--manifest", str(invalid)], capture_output=True, text=True)
                    self.assertEqual(process.returncode, 1, process.stdout)
                    self.assertIn(f"{message} digest mismatch", process.stderr)
            path = release / "cert_425_N1.json.gz"
            path.write_bytes(gzip.compress((source / path.stem).read_bytes() + b" ", mtime=0))
            with self.assertRaisesRegex(Invalid, "certificate digest mismatch"):
                verify_table(release, 3)

    def test_gzip_filename_and_payload_n_must_agree(self):
        with self.packed_table() as (_, release, _):
            path = release / "cert_425_N1.json.gz"
            shutil.copyfile(release / "cert_425_N2.json.gz", path)
            with self.assertRaisesRegex(Invalid, "certificate N mismatch"):
                verify_file(path)


class LeanEndpointTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        process = subprocess.run([sys.executable, "-O", str(ROOT / "src/check_lean_axioms.py")],
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 encoding="utf-8", check=True)
        cls.reports = process.stdout.splitlines()

    def check_endpoint(self, name, n, value):
        prefix = f"{name} : Exact {n} {value} ["
        matching = [line for line in self.reports if line.startswith(prefix) and line.endswith("]")]
        self.assertEqual(len(matching), 1, prefix)
        dependencies = matching[0][len(prefix):-1]
        self.assertLessEqual(set(dependencies.split(", ")) if dependencies else set(), ALLOWED)

    def test_exact_65(self):
        self.check_endpoint("Erdos425.N65.exact_value", 65, 32)
        self.check_endpoint("Erdos425.N70.Derived65.exact_value", 65, 32)

    def test_exact_66(self):
        self.check_endpoint("Erdos425.N70.Derived66.exact_value", 66, 32)

    def test_exact_67(self):
        self.check_endpoint("Erdos425.N70.Derived67.exact_value", 67, 33)

    def test_exact_68(self):
        self.check_endpoint("Erdos425.N70.Derived68.exact_value", 68, 33)

    def test_exact_69(self):
        self.check_endpoint("Erdos425.N70.Derived69.exact_value", 69, 33)

    def test_exact_70(self):
        self.check_endpoint("Erdos425.N70.exact_value", 70, 33)

    def test_exact_71(self):
        self.check_endpoint("Erdos425.N70.Derived71.exact_value", 71, 34)

    def test_exact_72(self):
        self.check_endpoint("Erdos425.N70.Derived72.exact_value", 72, 35)

    def test_exact_73(self):
        self.check_endpoint("Erdos425.N70.Derived73.exact_value", 73, 36)


class ReplayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sample = json.loads(json.dumps(mine(18)))

    def altered(self):
        return copy.deepcopy(self.sample)

    def test_strict_pairs(self):
        self.assertTrue(witness_ok(4, [1, 2, 4]))
        self.assertFalse(witness_ok(6, [1, 2, 3, 6]))
        self.assertFalse(witness_ok(6, [1, True, 6]))

    def test_exhaustive_1_through_18(self):
        seed = []
        prefix = oeis_prefix()
        for n in range(1, 19):
            with self.subTest(n=n):
                data = json.loads(json.dumps(mine(n, seed)))
                self.assertGreater(verify(data, n), 0)
                self.assertEqual(data["value"], direct_optimum(n))
                self.assertEqual(data["value"], prefix[n])
                seed = data["witness"]

    def test_missing_block_option(self):
        data = self.altered()
        data["blocks"][0]["options"].pop()
        with self.assertRaisesRegex(Invalid, "options"):
            verify(data)

    def test_fake_occupied_bit(self):
        data = self.altered()
        data["blocks"][0]["options"][0][0] |= 1 << len(data["ratios"])
        with self.assertRaisesRegex(Invalid, "options"):
            verify(data)

    def test_clique_omits_vertex(self):
        data = self.altered()
        node = next(node for node in tree_nodes(data["tree"]) if node[0] == "c" and node[1])
        node[1].pop()
        with self.assertRaisesRegex(Invalid, "omit"):
            verify(data)

    def test_forged_collision_reference(self):
        data = self.altered()
        node = next(node for node in tree_nodes(data["tree"])
                    if node[0] == "d" and any(ref < 0 for _, ref in node[1]))
        entry = next(entry for entry in node[1] if entry[1] < 0)
        entry[1] = -1_000_000
        with self.assertRaisesRegex(Invalid, "collision witness"):
            verify(data)

    def test_missing_branch(self):
        data = self.altered()
        node = next(node for node in tree_nodes(data["tree"]) if node[0] in ("p", "v"))
        node.pop()
        with self.assertRaisesRegex(Invalid, "invalid array"):
            verify(data)

    def test_duplicate_keys_and_noninteger_json(self):
        with workspace() as directory:
            path = directory / "invalid.json.gz"
            for raws, message in (
                    ((b'{"n":1,"n":2}', b'{"a":{"n":1,"n":2}}'), "duplicate JSON key"),
                    ((b'{"n":1.0}', b'{"n":NaN}', b'{"n":Infinity}'), "non-integer")):
                for raw in raws:
                    with self.assertRaisesRegex(Invalid, message):
                        load_json(raw)
                    path.write_bytes(gzip.compress(raw, mtime=0))
                    with self.assertRaisesRegex(Invalid, message):
                        read_json(path)

    def test_optimized_cli_rejects_tampering(self):
        data = self.altered()
        node = next(node for node in tree_nodes(data["tree"]) if node[0] in ("p", "v"))
        with workspace() as directory:
            cert = dump(directory / "cert_425_N18.json", data)
            command = [sys.executable, "-O", str(ROOT / "src/verify_certificate.py"), str(cert)]
            good = subprocess.run(command, capture_output=True, text=True, check=True)
            self.assertIn("OK N=18", good.stdout)
            node.pop()
            dump(cert, data)
            bad = subprocess.run(command, capture_output=True, text=True)
            self.assertEqual(bad.returncode, 1, bad.stdout)
            self.assertIn("invalid array", bad.stderr)

    def test_table_binding_and_resume(self):
        with workspace() as directory:
            for n in range(1, 4):
                dump(directory / f"cert_425_N{n}.json", mine(n))
            write_table(directory)
            self.assertEqual(verify_table(directory, 3)[0], 3)
            with self.assertRaisesRegex(Invalid, "invalid array"):
                verify_table(directory, 4)
            csv = directory / "table.csv"
            header, first, second, third = csv.read_text(encoding="ascii").splitlines()
            csv.write_text("\n".join((header, first, third, second)) + "\n", encoding="ascii")
            with self.assertRaisesRegex(Invalid, "CSV/JSON mismatch"):
                verify_table(directory, 3)
            write_table(directory)
            first_path, second_path = (directory / f"cert_425_N{n}.json" for n in (1, 2))
            first_path.write_bytes(second_path.read_bytes())
            with self.assertRaisesRegex(Invalid, "digest mismatch"):
                verify_table(directory, 3)

    def test_lean_generation_and_audit(self):
        with workspace() as directory:
            lean = directory / "lean"
            (lean / "Erdos425").mkdir(parents=True)
            for name in ("lean-toolchain", "lakefile.toml", "Erdos425/Soundness.lean"):
                shutil.copyfile(ROOT / "lean" / name, lean / name)
            cert = dump(directory / "cert_425_N18.json", self.sample)
            options = dict(parts=3, max_nodes=6, fragment_nodes=4, lower_chunk=12)
            artifacts = generate([cert], lean, **options)
            endpoint = lean / "Erdos425/N18"
            self.assertEqual(len(list(endpoint.glob("Part*.lean"))), 3)
            self.assertGreater(len(list((endpoint / "Chunks").glob("Chunk*.lean"))), 3)
            self.assertEqual(generate([cert], lean, check=True, **options), artifacts)
            process = subprocess.run([lake_path(), "--wfail", "build"], cwd=lean,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                     text=True, encoding="utf-8")
            self.assertEqual(process.returncode, 0, process.stdout)
            checked = audit(lean, required_exact={})
            self.assertIn("Erdos425.N18.exact_value", checked)
            self.assertTrue(all(d <= ALLOWED for d in checked.values()))
            main = lean / "Main.lean"
            main.write_bytes(main.read_bytes() + b"\n")
            with self.assertRaisesRegex(ValueError, "generated files differ"):
                generate([cert], lean, check=True, **options)

    def test_audit_rejects_unlisted_axiom_and_forbidden_source(self):
        with self.assertRaisesRegex(ValueError, "disallowed"):
            check_output("'Demo' depends on axioms: [propext, Lean.ofReduceBool]", ["Demo"])
        with self.assertRaisesRegex(ValueError, "missing or unexpected"):
            check_output("'Demo' does not depend on any axioms", ["Demo", "Missing"])
        with self.assertRaisesRegex(ValueError, "expected one signature Exact 67 33"):
            check_output("'Demo' does not depend on any axioms\nDemo : Erdos425.Exact 67 32",
                         ["Demo"], {"Demo": (67, 33)})
        with self.assertRaisesRegex(ValueError, "missing exact endpoint reports"):
            check_output("'Demo' does not depend on any axioms", ["Demo"], {"Demo": (67, 33)})
        with workspace() as directory:
            source = directory / "audit_axioms.lean"
            source.write_text("#print axioms Demo\n", encoding="ascii")
            with self.assertRaisesRegex(ValueError, "missing exact endpoint directives"):
                audit(directory)
            source.write_text("#check sorry\n", encoding="ascii")
            with self.assertRaisesRegex(ValueError, "forbidden token"):
                scan(directory)


if __name__ == "__main__":
    unittest.main(verbosity=2)
