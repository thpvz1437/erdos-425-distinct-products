# Erdős #425 certificate format

`F(N)` is the largest cardinality of a subset of `{1, …, N}` whose
products are distinct over all pairs `a < b`. The set `{1,2,4}` is valid,
and `{1,2,3,6}` has the collision `1 × 6 = 2 × 3`. The pinned values
for `1 ≤ N ≤ 64` are from
[OEIS A400464](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A400/A400464.seq).

## Partition and ratio bits

For each prime `p > ⌊√N⌋`, form the block of multiples of
`p` in the interval. A number cannot belong to two such blocks because
their primes would have product greater than `N`. The core is the
complement of the union of these blocks. Blocks are in increasing prime
order, and vertices are in increasing numerical order.

For a strict pair `a < b`, write its reduced ratio as
`(a/gcd(a,b), b/gcd(a,b))`. Retain precisely the ratios occurring in at
least two distinct blocks, counting the core as one block. Sort the retained
ratios lexicographically. Entry `i` owns the bit `2^i`, with
zero-based indexing. A selection occupies the bit if any of its strict pairs
has that ratio. Multiple occurrences within one block occupy one bit.
Occurrences in disjoint blocks give the rectangle `ad = bc`. Its four
vertices are distinct, so a valid selection cannot occupy the same bit in
two blocks.

Each outer block lists every subset with distinct strict-pair products.
Subsets appear in ascending order of the binary selector on the block's
ascending vertex list, with illegal subsets omitted. Each option stores
its exact occupied mask and the ascending list of selected vertices. The
independent verifier enumerates these choices from the interval and checks
the serialized lists, including empty and singleton choices.

## Bellman bound

A row maps an exact occupied mask to the largest size attainable in the
processed outer blocks. Start at `{0: 0}`. For current entry `(s,v)` and
block option `(b,A_b)`, transition only when `s & b == 0`. Accumulate
the maximum of `v + |A_b|` at `s | b`. Options of equal mask may be merged
by taking their largest sizes. The final outer bound under core occupancy
`u` is the maximum score in a final entry disjoint from `u`.
The certificate encodes the options, and the verifier rebuilds exact
rows. Lean certifies each transition in little-endian sparse tries and
checks the final disjoint maxima. It may replay the blocks in reverse
order because the same disjoint selection condition applies in either order.

## Core tree

A state contains forced-in vertices, a live undecided pool, and a list
of pair bans in chronological order. Initially the forced list and bans
are empty and the pool is the whole core. For a legal set fitting a state,
each forced vertex is present, each core vertex present is forced or live,
and no banned pair is fully present. A product conflict is any pair of
distinct strict pairs with equal product. Build the collision dictionary by
sorting the tuples `(a,b,c,d)` lexicographically, with `(a,b) < (c,d)`
lexicographically. A negative reference `-i-1` cites collision `i`.
A nonnegative reference `j` cites pair ban `j` in that state.
Every conflict reference must lie entirely in the forced set plus the
vertices explicitly under consideration.

The two most frequent retained ratios in the core are tried first, with
lexicographic tie-breaking. Use fewer than two if the dictionary is
smaller. For each ratio consider core pairs lexicographically, skipping any
pair with an endpoint outside the forced set and live pool. Split on
whether both endpoints of the first remaining pair are present. The yes
child forces both endpoints in and advances to the next ratio. The no
child appends a ban and continues at the next pair of the current ratio.
After the two phases, split on an undecided core vertex being present or
absent. Conflict closures, deletions, and cover leaves may occur during
either phase.

| JSON node | Meaning |
| --- | --- |
| `["x", ref]` | A cited conflict already lies in the forced set. |
| `["d", [[v, ref], ...], child]` | Each live vertex `v` is impossible under a conflict on the forced set plus `v`. Delete these distinct vertices before the child. |
| `["p", a, b, yes, no]` | A first-pair split. Both children are mandatory. |
| `["v", v, yes, no]` | A live vertex split. Both children are mandatory. |
| `["c", [[vertices, refs], ...]]` | Disjoint nonempty cliques partition the live pool. Each reference excludes one pair of clique vertices, in strict index-pair order on the supplied vertex list. |

A cover leaf checks that forced count plus clique count plus the Bellman
bound at the forced ratios is at most the claimed value. Each clique
adds at most one vertex. The matched lower witness gives equality.
The miner chooses branch vertices and covers heuristically. The verifier
reconstructs all arithmetic, branches, and coverage independently.

## Files and replay

`cert_425_N<N>.json` has the exact keys `schema`, `n`, `value`,
`witness`, `core`, `ratios`, `blocks`, `priorities`, and `tree`.
The schema is `erdos425-v1`. A block has the keys `prime`, `values`,
and `options`. The witness must be sorted, have exactly `value` distinct
members of the interval, and pass the strict-product test. Certificates
use integer JSON numbers. All JSON readers used for replay reject duplicate
keys at every depth, noninteger numbers and nonfinite constants.
A filename encodes the same `N` as its payload.

`table.json` uses `erdos425-table-v1` and has ordered `rows` for every
`N = 1, …, M`. Each gives `n`, `value`, `witness`, `certificate`
and the lowercase hexadecimal `sha256` of the certificate bytes.
`table.csv` mirrors the rows with header `n,value,certificate,sha256`.
Replay verifies the row count, order, names, hashes, both exact bounds, and
equality of the table and certificate witnesses. The optional OEIS check
compares all 64 pinned terms offline. The v1.0.0 table extends to 87 with
`F(87) = 40`. The miner writes direct proof files for every `N`, covering every
jump and right endpoint of a plateau. It atomically installs each proof
after optimized-Python replay and revalidates existing proofs on resume.
Once the run finishes, it regenerates table files for the contiguous
prefix starting at 1.

### Gzip release attachments

`pack_release.py --end M` writes `cert_425_N<N>.json.gz` for each
`N` from 1 through `M`. It streams the original bytes into gzip with
an empty stored filename, `mtime=0` and compression level 6. The output
directory defaults to the repository's `release/` directory and can be selected
with `--out-dir`.

The packer writes `certificate/release_manifest.json` with schema
`erdos425-release-v1`. Its `files` array contains one entry per attachment,
in increasing `N`. Each entry records `filename`, `compressed_sha256`,
`compressed_bytes`, `uncompressed_sha256` and `uncompressed_bytes`.
Both SHA-256 values are lowercase hexadecimal. The uncompressed digest
is the same byte-level digest used by the existing JSON and CSV tables.
Ship `table.json`, `table.csv`, the manifest and all listed attachments.

The table continues to use the canonical `.json` name in every row.
Replay reads a plain certificate when present and otherwise tries its
`.json.gz` attachment. With `--manifest`, the table verifier requires
one gzip attachment for every row and checks both hashes and both lengths.
Gzip decoding also checks the stream trailer, including its CRC. The
standalone certificate verifier and the Lean generator accept `.json.gz`
paths and can validate them against the same manifest with `--manifest`.
Both formats use the same strict JSON parser and certificate replay.

`tree_nodes.csv` records the core tree node count and uncompressed SHA-256
for each index. Every node contributes one of the five node-tag strings
to the canonical v1 bytes. These strings occur only as tree node tags.
With the gzip files in `certificate/`, `python paper/generate_paper_data.py
--check --count-from certificate` checks both streams against the manifest
and compares this census and all paper data byte for byte. Mathematical
replay uses `verify_table.py`, which checks each node and counts its visit.

## Lean replay

Lean uses `Std` from 4.35.0. The kernel checks occupancy witnesses,
Bellman inequalities, product conflicts, and all core branches with closed
Boolean evidence. The lower proof checks strict increase of the sorted
products of every strict pair. When split, the pieces check their own
order and the joins check the boundary products. The generator balances
work across `--parts` independent `PartNNN` modules. Each part imports
independent source files under `Chunks/`, capped at `--max-nodes` nodes
each. Within a chunk, `--fragment-nodes` controls the size of each
kernel computation. The top module assembles opaque fragment theorems
via links. On memory-constrained machines, pass groups of chunk paths
to Lake ahead of the top-level build to cap concurrent Lean processes.

The direct replays prove `Exact 65 32` and `Exact 70 33`. The upper bound
at 70 gives the bound 32 at 65 and 66 using the isolated prime 67, and the
bound 33 at 67 through 69 by monotonicity. Adjoining 67 to the witness at
66 proves the lower bound at 67. The same witness fits at 68 and 69.
At 71 through 73, adding the interval length to the upper bound at 70
and checking matching witnesses gives 34, 35 and 36. The fixed witness
at 72 is read from `certificate/derived_witnesses.json`, and adjoining
73 gives the witness at 73. `Propagation.lean` proves the lower bounds
and upper-bound implications. `Derived.lean` applies the checked upper
bound at 70, yielding nine consecutive exact values from 65 through 73
with both a direct and a derived proof at 65.

`audit_axioms.lean` names the public bound and exact-value results for
dependency inspection. `check_lean_axioms.py` checks the exact report
names and permits the dependency names `propext`, `Classical.choice`,
and `Quot.sound`. It scans the Lean sources for forbidden constructs and
independently requires the ten declarations for these nine endpoints to
have the expected `Exact N k` signatures and audit reports.

```powershell
python src/mine_425.py --n 65
python -O src/verify_certificate.py certificate/cert_425_N65.json
python src/mine_425.py --end 87
python -O src/verify_table.py --expected-max-n 87 --check-oeis-prefix
python src/gen_lean.py --certs certificate/cert_425_N65.json certificate/cert_425_N70.json --parts 32
Push-Location lean
lake --wfail build Erdos425.N70.Propagation Erdos425.N70.Derived Erdos425
Pop-Location
python -O src/check_lean_axioms.py
python tests/test_verify_425.py
```

Use the same generator arguments with `--check` to compare artifacts without
writing. Build the Lean modules before running the endpoint audit tests.

After the miner has written the completed table, package and replay it
from the project root.

```powershell
$release = 'release'
python src/pack_release.py --end 87 --out-dir $release
Copy-Item certificate/table.json,certificate/table.csv,certificate/release_manifest.json -Destination $release
python -O src/verify_table.py --directory $release --expected-max-n 87 --check-oeis-prefix --manifest (Join-Path $release release_manifest.json)
```
