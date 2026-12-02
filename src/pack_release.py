"""Pack a contiguous prefix of #425 certificates as deterministic gzip attachments."""
import argparse
import gzip
import hashlib
import json
import sys
from pathlib import Path
from tempfile import NamedTemporaryFile

from verify_certificate import MANIFEST_SCHEMA, ROOT, require

BLOCK_SIZE = 1024 * 1024
DEFAULT_OUT = ROOT / "release"


def pack_certificate(source, destination):
    uncompressed = hashlib.sha256()
    uncompressed_bytes = 0
    compressed = hashlib.sha256()
    compressed_bytes = 0
    with NamedTemporaryFile(dir=destination.parent, prefix=f".{destination.name}.",
                            suffix=".tmp", mode="w+b", delete=False) as output:
        staged = Path(output.name)
        try:
            with source.open("rb") as original, gzip.GzipFile(
                    filename="", fileobj=output, mode="wb", mtime=0, compresslevel=6) as stream:
                while block := original.read(BLOCK_SIZE):
                    uncompressed.update(block)
                    uncompressed_bytes += len(block)
                    stream.write(block)
            require(uncompressed_bytes > 0, f"empty certificate {source.name}")
            output.seek(0)
            while block := output.read(BLOCK_SIZE):
                compressed.update(block)
                compressed_bytes += len(block)
            output.close()
            staged.replace(destination)
        finally:
            output.close()
            staged.unlink(missing_ok=True)
    return {"filename": destination.name, "compressed_sha256": compressed.hexdigest(),
            "compressed_bytes": compressed_bytes, "uncompressed_sha256": uncompressed.hexdigest(),
            "uncompressed_bytes": uncompressed_bytes}


def pack_release(directory, out_dir, end=87):
    require(end >= 1, "expected a positive end N")
    sources = [directory / f"cert_425_N{n}.json" for n in range(1, end + 1)]
    for source in sources:
        require(source.is_file(), f"missing certificate {source}")
    out_dir.mkdir(parents=True, exist_ok=True)
    entries = [pack_certificate(source, out_dir / (source.name + ".gz")) for source in sources]
    manifest = {"schema": MANIFEST_SCHEMA, "files": entries}
    manifest_path = directory / "release_manifest.json"
    with NamedTemporaryFile(dir=directory, prefix=".release_manifest.", suffix=".tmp",
                            delete=False) as output:
        staged = Path(output.name)
        try:
            output.write((json.dumps(manifest, indent=2) + "\n").encode("ascii"))
            output.close()
            staged.replace(manifest_path)
        finally:
            output.close()
            staged.unlink(missing_ok=True)
    return manifest_path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cert-dir", type=Path, default=ROOT / "certificate")
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT)
    parser.add_argument("--end", type=int, default=87)
    args = parser.parse_args()
    try:
        manifest = pack_release(args.cert_dir, args.out_dir, args.end)
    except (OSError, ValueError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1
    print(f"OK packed={args.end} out={args.out_dir} manifest={manifest}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
