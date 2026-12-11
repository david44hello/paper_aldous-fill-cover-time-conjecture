# Weighted Cover Times for Reversible Chains (Aldous–Fill Conjecture)

This Lean 4.35.0 library formalizes **64 unconditional theorems** (zero external hypotheses, zero custom axioms, zero `sorry` in proof modules) from the 25-page `v1.02` paper *The Aldous–Fill (1994) Cover-Time Conjecture Holds Asymptotically for All Weighted Chains and Exactly for Trees, Cycles, and Unicyclic Graphs*. [Paper archive](https://doi.org/10.5281/zenodo.24985185)

| Printed result | Standalone Comparator targets (`lean/RegistryChallenge.lean`) |
| --- | --- |
| Theorem 1.1(1) | `Cover.weighted_feige`, `Cover.weighted_feige_uniform`, `Cover.lazy_complete_exact`, `Cover.complete_leading_constant` |
| Lemma 2.1(3) | `Cover.cover_green_posdef`, `Cover.green_variational` |
| Theorem 1.4(2) | `Cover.cover_kron_monotone`, `Cover.cover_leaf_gain` |
| Theorem 1.4(3), Lemma 6.2 | `Cover.leaf_peeling` |
| Theorem 1.4(4b) | `Cover.weighted_kron_trace`, `Cover.kron_harmonic_step` |
| Theorem 1.5(1), Lemma 6.1 | `Cover.cycle_cover_minimum` |
| Theorem 1.6 | `Cover.clique_cover_lower`, `Cover.clique_cover_minimum` |

Fifty additional unconditional theorems in `Cover/` establish the complete finite cover-time system, reversible hitting reciprocity, Caro–Wei peeling, stationary Matthews lower bound, Ohwa's cycle indicator and grounded potentials, coupon-collector harmonic recursion, cubic-envelope surplus rigidity, Cover-Green equilibrium, and tree resistance scaling. The path-space Markov-property derivation of the finite first-step system, **Theorem 1.1(2–3)**, **Theorem 1.2**, **Corollary 1.3**, **Theorem 1.4(1),(4a)**, **Theorem 1.5(2–4)**, and **Theorem 1.7** are outside this formalization and listed explicitly in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

Run `bash scripts/check.sh` with pinned Lean and Mathlib `v4.35.0` to build and audit all `64` mapped declarations (`PrintAxioms.lean` and `AUDIT.md`). Run `lake comparator --config=comparator.json` to compare the `14` standalone headline statements and solutions (`RegistryChallenge.lean`, 275 lines, carries `14` deliberate statement-side `sorry` placeholders; all `24` proof modules under `Cover.lean`, `Cover/*`, and `RegistrySolution.lean` have zero `sorry` and zero custom axioms). [Proof guide](WHAT_TO_READ.md) · [Claim map](CLAIM_MAP.tsv) · [Axiom audit](AUDIT.md) · [Proof notes](AUDIT_NOTES.md)

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
