# The Aldous–Fill (1994) Cover-Time Conjecture Holds Asymptotically for All Weighted Chains and Exactly for Trees, Cycles, and Unicyclic Graphs

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (December 20, 2026 UTC; mathematics unchanged, Palomar registry and Lean 4 formalization links added)  
**Preprint (Hexagon Math):** [hexagonmath.org/2612.00837](https://hexagonmath.org/2612.00837)  
**Preprint (Zenodo Concept DOI — latest version):** [10.5281/zenodo.24985184](https://doi.org/10.5281/zenodo.24985184) (v1: [10.5281/zenodo.24985185](https://doi.org/10.5281/zenodo.24985185))  
**Palomar Registry:** [`PALOMAR-2026-12-14-000049`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000049&version=1)  
**Lean 4 Formalization:** [`v2.02`](https://github.com/david44hello/paper_aldous-fill-cover-time-conjecture/tree/v2.02)

[v2 Preprint PDF](paper/Goel_Aldous_Fill_Cover_Time_Conjecture_v2.pdf) · [v2 LaTeX source](paper/Goel_Aldous_Fill_Cover_Time_Conjecture_v2.tex)

## Abstract

Aldous and Fill's Open Problem 6.30 (1994) conjectures that among all finite irreducible reversible Markov chains on n states, the simple random walk on K_n minimizes the stationary expected cover time. We resolve the sharp weighted asymptotic problem and prove the exact bound across major weighted and unweighted regimes. First, for every reversible chain (n ≥ 16) with arbitrary edge weights and stationary self-loop probability p̄_loop, we prove an explicit bound with sharp leading term (n ln n)/(1 − p̄_loop), extending the stationary version of Feige's (1995) unweighted bound. Second, across all weights and self-loops we establish the exact bound for all trees, cycles, rank-one cliques, unicyclic graphs (n ≥ 5), and sufficiently forest-decorated graphs (including multi-leaf coronas), as well as large sparse, planar, and minor-free weighted graphs, dense unweighted regular graphs, and linear-degree regular expanders. Finally, positive definiteness and Schur-complement monotonicity of the continuous-time cover-occupation matrix reduce the remaining n ≥ 5 conjecture to a single vertex-elimination inequality. Parts of the results are verified in Lean.

## Contents

- `paper/Goel_Aldous_Fill_Cover_Time_Conjecture_v2.pdf` — Version `v2` preprint PDF (25 pages, US Letter).
- `paper/Goel_Aldous_Fill_Cover_Time_Conjecture_v2.tex` — Complete standalone comment-free LaTeX source for version `v2`.
- Lean 4 formalization preserved verbatim at tag [`v2.02`](https://github.com/david44hello/paper_aldous-fill-cover-time-conjecture/tree/v2.02) (registered at [`PALOMAR-2026-12-14-000049`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000049&version=1)).

## Rights

All rights reserved for the preprint PDF and LaTeX source. The Lean 4 formalization at tag `v2.02` carries its own open-source license.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (43 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 12:48:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980928** (`2026-12-20 12:57:57 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
