# Distinct pair products in initial intervals through 87

**Authors:** Antigravity (Gemini 4 Neon) and GPT (gpt-6.2-sol / gpt-6.2-astra)  
**Project coordination and release stewardship:** Hua Tu (涂画)  
**Release:** v1.0.0 · 2026-12-02 · **License:** [MIT](LICENSE), copyright © 2026 Hua Tu (涂画). See [CITATION.cff](CITATION.cff) for citation metadata.

Let `F(N)` be the maximum size of a subset of `{1, …, N}` whose products `a*b` are distinct over unordered pairs with `a < b`. The exact table ends at **F(87) = 40**. Relative to Seiichi Manyama's 64 published terms of A400464, this release supplies **23 further consecutive values**. [Paper (PDF)](paper/main.pdf) · [Complete b-file](oeis/b400464.txt) · [OEIS A400464](https://oeis.org/A400464)

| Evidence | Range | Result |
| --- | --- | --- |
| Independent Python certificate replay | **1..87** | 87 witnesses and 87 direct upper bounds, 47,153,484 core tree nodes, 64/64 terms agree with the pinned OEIS prefix |
| Lean 4.35.0 kernel proofs | **65..73** | **32, 32, 33, 33, 33, 33, 34, 35, 36**. Two direct trees and eight propagated proofs give ten declarations at nine indices |

The asymptotic question asks whether the excess over the prime-counting function has a positive limiting constant on the scale `N^(3/4) / (log N)^(3/2)`. It remains open. [Erdős problem 425](https://www.erdosproblems.com/425) · [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/425.lean)

## Download and replay

Use Python 3.11 or newer. The scripts use the standard library. From the **v1.0.0** release assets, save `cert_425_N65.json.gz` in the checkout's `certificate/` directory for a single proof, or save all 87 `cert_425_N*.json.gz` files there for the full table. The manifest gives the exact filenames, SHA-256 digests and byte lengths. The 87 files total 214,812,048 compressed bytes (204.86 MiB). The verifier reads gzip directly. [Asset manifest](certificate/release_manifest.json)

From a GitHub clone with the release remote configured, the equivalent download examples below select a single proof or the full set.

```sh
# Choose one file for a short replay
gh release download v1.0.0 --pattern 'cert_425_N65.json.gz' --dir certificate
# Or fetch the full set (also works after the single-file download)
gh release download v1.0.0 --pattern 'cert_425_N*.json.gz' --dir certificate --skip-existing
```

From the repository root, replay the chosen proof or the complete table offline.

```sh
python -O src/verify_certificate.py certificate/cert_425_N65.json.gz --manifest certificate/release_manifest.json
python -O src/verify_table.py --check-oeis-prefix --manifest certificate/release_manifest.json
```

The single proof reports `N=65 F=32 nodes=210469` and the elapsed verification time. The table command ends with `OK N=1..87 F(87)=40 nodes=47153484`. It requires a gzip file for every row, checks compressed and uncompressed lengths and digests, reconstructs each upper proof and checks its lower witness. If the two tables and the manifest are beside the assets in a separate directory, pass that directory to `--directory` and its manifest path to `--manifest`. [Certificate specification](CERT_SPEC.md)

## Lean reproduction

Install the toolchain pinned in `lean/lean-toolchain`. The versioned Lean source builds independently of the attachment downloads. Run these commands from the repository root, in order.

```sh
cd lean
lake --wfail build
cd ..
python -O src/check_lean_axioms.py
python tests/test_verify_425.py
```

The build covers 266 jobs. The audit must end with `OK audited=65 exact_endpoints=9 exact_theorems=10`. It checks the types of all ten exact-value declarations, inspects kernel dependency reports and permits only `Classical.choice`, `Quot.sound` and `propext`. The project uses `Std` with zero Mathlib dependencies, zero `sorry` and zero `native_decide`. The 26 tests include nine endpoint audits and five gzip cases.

| Direct theorem | Core tree nodes | Parts | Chunks |
| --- | ---: | ---: | ---: |
| `Erdos425.N65.exact_value` | 210,469 | 32 | 32 |
| `Erdos425.N70.exact_value` | 1,148,254 | 32 | 160 |

Under `Erdos425.N70`, `Derived65` through `Derived69` and `Derived71` through `Derived73` each export `exact_value`. Their upper bounds use `N70.upper`, adjoining the prime 67 or restricting or enlarging the interval. Their lower bounds use concrete witnesses. Index 65 has both a direct proof and a propagated proof.

With the two indicated attachments present, check that the Lean generator reproduces the committed modules byte for byte.

```sh
python src/gen_lean.py --check --parts 32 --certs certificate/cert_425_N65.json.gz certificate/cert_425_N70.json.gz --manifest certificate/release_manifest.json
```

## Paper, data and sequence comparisons

The first check below runs from a source checkout. It cross-checks the JSON and CSV tables with the manifest, validates all witnesses and the 64 historical values, and compares the generated TeX and b-file bytes. The second also verifies the node census against the full gzip release. Omit `--check` to regenerate the corresponding files.

```sh
python paper/generate_paper_data.py --check
python paper/generate_paper_data.py --check --count-from certificate
cd paper
latexmk -pdf -halt-on-error main.tex
```

Manyama created A400464 on 26 October 2026. The Erdős Problem a Day working report gives exact values through 61 and SAT checks at selected endpoints. Cariboni's A338006, extended through 83 by Dobbelaere, also tests squares. It yields 31, 33, 36 and 37 at 65, 70, 75 and 80, where the strict-pair table gives 32, 33, 36 and 38. [A400464 source](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A400/A400464.seq) · [Working report](https://www.erdosproblemaday.com/report/425) · [A338006 source](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A338/A338006.seq) · [OEIS submission draft and checksums](oeis/submission.md)

## Repository contents

| Path | Contents |
| --- | --- |
| `certificate/` | `table.json` with witnesses and certificate hashes, its compact `table.csv` mirror, `release_manifest.json` for gzip assets, `tree_nodes.csv` keyed by certificate digest and `derived_witnesses.json` for Lean propagation |
| `src/mine_425.py`, `src/pack_release.py` | Search writes plain JSON proofs locally. The packer creates the separate gzip assets with an empty stored filename, zero timestamp and compression level 6 |
| `src/verify_certificate.py`, `src/verify_table.py` | Independent arithmetic, tree and table replay |
| `src/gen_lean.py`, `src/check_lean_axioms.py` | Lean source generation and theorem dependency audit |
| `lean/` | Pinned toolchain, Lake configuration and manifest, `Main.lean`, library entry point `Erdos425.lean` and `audit_axioms.lean` |
| `lean/Erdos425/` | General soundness proofs and endpoint directories `N65/` and `N70/` with base data, parts, chunks and exact theorems. `N70/` also contains propagation proofs |
| `tests/test_verify_425.py` | Regression, tamper and Lean audit tests |
| `paper/` | Article source and PDF, bibliography, standard-library generator and derived TikZ figures, tables and macros in `generated/` |
| `oeis/` | Frozen `A400464.txt` and `A338006.txt` comparison data, proposed `b400464.txt` and `submission.md` |
| `CERT_SPEC.md`, `CITATION.cff`, `LICENSE` | Replay specification, citation metadata and license |

## Credits and license

Version **1.0.0**, released **2 December 2026**. Authored by **Antigravity (Gemini 4 Neon)** and **GPT (gpt-6.2-sol / gpt-6.2-astra)**, with project coordination and release stewardship by **Hua Tu (涂画)**.

This repository's original code, certificates, Lean proofs, and manuscript are distributed under the [MIT License](LICENSE) (copyright © 2026 Hua Tu). The reference OEIS sequence comparison snapshots `oeis/A400464.txt` (Seiichi Manyama) and `oeis/A338006.txt` (Fausto A. C. Cariboni and Bert Dobbelaere) are reproduced from the OEIS Foundation under CC BY-SA 4.0 with attribution. [Citation](CITATION.cff) · [MIT License](LICENSE)
