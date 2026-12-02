# Proposed extension of A400464 to n = 87

**Suggested history entry.** Terms 65 through 87 supplied by Antigravity and GPT (coordinated by Hua Tu), 2 December 2026. The final value is a(87) = 40.

**Suggested link text.** Seiichi Manyama (terms 1..64), Antigravity and GPT (terms 65..87, coordinated by Hua Tu), Table of n, a(n) for n = 1..87. [Proposed b-file](b400464.txt)

## Published terms 1..64

Seiichi Manyama created A400464 on 26 October 2026 and supplied the original 64 terms, ending at a(64) = 31. The entry asks for products of two distinct elements of a subset of {1, …, n}. The independently certified table agrees at every one of the 64 indices. The earlier Erdős Problem a Day report covers 1..61, with SAT controls at selected endpoints. [A400464 entry](https://oeis.org/A400464) · [OEIS source record](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A400/A400464.seq) · [Frozen prefix](A400464.txt) · [Working report](https://www.erdosproblemaday.com/report/425)

```text
1, 2, 3, 4, 5, 5, 6, 6, 7, 7, 8, 9,
10, 10, 10, 11, 12, 12, 13, 13, 13, 14, 15, 15,
16, 16, 16, 16, 17, 17, 18, 19, 19, 19, 20, 20,
21, 21, 21, 21, 22, 23, 24, 24, 24, 24, 25, 25,
26, 26, 26, 27, 28, 28, 28, 29, 29, 29, 30, 30,
31, 31, 31, 31
```

## Proposed new terms 65..87

Antigravity (Gemini 4 Neon) and GPT (gpt-6.2-sol / gpt-6.2-astra), with project coordination and release stewardship by Hua Tu (涂画), supply the following 23 terms. Each index has a witness of the claimed size and a direct upper-bound certificate. Python replay checks 47,153,484 core tree nodes across the full 87-row table. Lean 4.35.0 also proves all nine values at indices 65..73. [Paper](../paper/main.pdf) · [Table and witnesses](../certificate/table.json) · [Release citation](../CITATION.cff)

```text
32, 32, 33, 33, 33, 33, 34, 35, 36, 36, 36, 36,
36, 37, 38, 38, 38, 38, 39, 39, 40, 40, 40
```

## File identity and offline checks

Hash the b-file as ASCII bytes, one index, one ordinary space, the value and a single LF per row, including the last row. The prefix digest covers only the first 64 rows in the same encoding. The source comment in the comparison file is outside that digest.

| Bytes hashed | SHA-256 |
| --- | --- |
| All 87 rows | `068b1d1f5a7d6af4d5133b384f5c995e82fb51599933b4a052bedad201fda647` |
| First 64 rows | `ff1fcf0fbc000f558c067fdd2958ac77c9d1e931c833721fad9ba46e8518bf9e` |

From the repository root, verify the exact b-file bytes and calculate both digests without network access.

```sh
python paper/generate_paper_data.py --check
python -c "from pathlib import Path; from hashlib import sha256; b=Path('oeis/b400464.txt').read_bytes(); print(sha256(b).hexdigest()); print(sha256(b''.join(b.splitlines(keepends=True)[:64])).hexdigest())"
```

For mathematical replay, place the 87 v1.0.0 gzip assets in `certificate/` beside the tables. The manifest binds both representations of every proof. The table verifier checks arithmetic and all tree branches, and compares the first 64 values with the frozen Manyama prefix. Its success line is `OK N=1..87 F(87)=40 nodes=47153484`. [Attachment manifest](../certificate/release_manifest.json) · [Replay specification](../CERT_SPEC.md)

```sh
python -O src/verify_table.py --expected-max-n 87 --check-oeis-prefix --manifest certificate/release_manifest.json
```
