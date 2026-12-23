# The Aldous–Fill (1994) Cover-Time Conjecture Holds Asymptotically for All Weighted Chains and Exactly for Trees, Cycles, and Unicyclic Graphs

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/IEYSS.TBGDT  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25551208  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.24985184  
**Preprint (Hexagon):** https://hexagonmath.org/2612.00837

[Read the paper](paper/Goel_Aldous_Fill_Cover_Time_Conjecture_v3.pdf) · [LaTeX source](paper/Goel_Aldous_Fill_Cover_Time_Conjecture_v3.tex)

## Abstract

Aldous and Fill's Open Problem 6.30 (1994) conjectures that among all finite irreducible reversible Markov chains on n states, the simple random walk on K_n minimizes the stationary expected cover time. We resolve the sharp weighted asymptotic problem and prove the exact bound across major weighted and unweighted regimes. First, for every reversible chain (n ≥ 16) with arbitrary edge weights and stationary self-loop probability p̄_loop, we prove an explicit bound with sharp leading term (n ln n)/(1 − p̄_loop), extending the stationary version of Feige's (1995) unweighted bound. Second, across all weights and self-loops we establish the exact bound for all trees, cycles, rank-one cliques, unicyclic graphs (n ≥ 5), and sufficiently forest-decorated graphs (including multi-leaf coronas), as well as large sparse, planar, and minor-free weighted graphs, dense unweighted regular graphs, and linear-degree regular expanders. Finally, positive definiteness and Schur-complement monotonicity of the continuous-time cover-occupation matrix reduce the remaining n ≥ 5 conjecture to a single vertex-elimination inequality.

## Contents

- `paper/Goel_Aldous_Fill_Cover_Time_Conjecture_v3.pdf` — preprint PDF (`v3`, 25 pages).
- `paper/Goel_Aldous_Fill_Cover_Time_Conjecture_v3.tex` — LaTeX source (`v3`).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_aldous-fill-cover-time-conjecture/tree/v2.02/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000049&version=1 ). The one checked statement (for finite weighted chains with at least 16 states: the first-step equations of the cover time have a solution, and the stationary average of every solution is larger than the bound in Equation 1.2 of Theorem 1.1) is proved unconditionally using only Lean's three standard axioms. The step from random paths to these equations, and the exact results for trees, cycles, and the other families of graphs are not formalized as stated.

The Lean folder also holds a library of supporting statements outside this check, listed in the files of the folder at tag `v2.02`.

## Rights

All rights reserved for the preprint PDF and LaTeX source. The Lean 4 formalization at tag `v2.02` carries its own open-source license.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (43 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 12:48:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980928** (`2026-12-20 12:57:57 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:12:59 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981274** (`2026-12-23 04:28:17 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
