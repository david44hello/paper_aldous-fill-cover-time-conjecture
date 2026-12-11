# Weighted Cover Times for Reversible Chains (Aldous–Fill Conjecture) — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.02 (December 8, 2026)  
**Paper:** *The Aldous–Fill (1994) Cover-Time Conjecture Holds Asymptotically for All Weighted Chains and Exactly for Trees, Cycles, and Unicyclic Graphs* (25 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.24985184 (v1.02: https://doi.org/10.5281/zenodo.24985185)  
**Hexagon:** https://hexagonmath.org/2612.00837

## Scope of the Lean 4 Formalization

This branch carries a **100% unconditional** Apache-2.0 Lean 4.35.0 formalization of **64 theorems** across **24 zero-sorry proof modules** (`lean/Cover.lean`, `22` submodules under `lean/Cover/`, and `lean/RegistrySolution.lean`, `26` `.lean` files total) from *The Aldous–Fill (1994) Cover-Time Conjecture Holds Asymptotically for All Weighted Chains and Exactly for Trees, Cycles, and Unicyclic Graphs* (`v1.02`):

- **Fourteen standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 275 lines, pure Mathlib, zero external hypotheses, `"definition_names": []`, 14 deliberate statement-side `sorry` placeholders):**
  1. **Theorem 1.1(1) — Weighted Feige Theorem with Arbitrary Self-Loops & Lazy Complete-Graph Sharpness (`4` targets):** `Cover.weighted_feige` (strict explicit finite bound `n/(1-p) * ((L-1)/(L+1)) * (L - log(L(L+1)) - 0.423)` for every connected weighted reversible chain with `n ≥ 16`), `Cover.weighted_feige_uniform` (uniform asymptotic constant `(1 - η) n log n / (1 - p)` with threshold `N` independent of weights and self-loops), `Cover.lazy_complete_exact`, and `Cover.complete_leading_constant`.
  2. **Lemma 2.1(3), Theorem 1.4(2)/(3)/(4b) & Lemma 6.2 — Cover-Green Positivity, Kron Reduction & Trees (`7` targets):** `Cover.cover_green_posdef`, `Cover.green_variational`, `Cover.cover_kron_monotone`, `Cover.cover_leaf_gain`, `Cover.leaf_peeling`, `Cover.weighted_kron_trace`, and `Cover.kron_harmonic_step` (with Conjecture 9.1's degree-weighted gap displayed as an explicit hypothesis).
  3. **Theorem 1.5(1) & Lemma 6.1 — Weighted Cycles with Arbitrary Self-Loops (`1` target):** `Cover.cycle_cover_minimum` (existence of the unique cycle cover system and exact lower bound `(T / T₀) n(n - 1)/2` for every `n ≥ 3`).
  4. **Theorem 1.6 — Rank-One Weighted Complete Graphs (`2` targets):** `Cover.clique_cover_lower` (exact quantitative cubic and self-loop surplus) and `Cover.clique_cover_minimum` (exact minimum `(k + 1) H_{k+1}` with unique equality iff uniform `a_i = 1/n` and zero holding masses `s_i = 0`).
- **Fifty supporting unconditional theorems (`lean/Cover/`):** prove existence, comparison, and uniqueness of the finite cover-time system (`dirichlet_solve`, `cover_system_exists`, `cover_system_unique`, `cover_first_step`), reversible hitting reciprocity and shorting (`reversible_hitting`, `weak_pair_resistance`, `weak_commute`), Caro–Wei peeling and stationary Matthews (`caro_wei`, `weakly_coupled_subset`, `stationary_matthews`, `euler_gamma_577`), Ohwa's cycle indicator and grounded potentials (`ohwa_indicator`, `cycle_poisson`, `cycle_voltage`, `arc_bellman`, `cycle_bellman_unique`), coupon-collector and cubic-envelope surplus (`coupon_harmonic`, `cubic_envelope`, `clique_gap_nonneg`, `clique_quadratic_surplus`), and Cover-Green/Schur/tree resistance helpers (`laplacian_regularization`, `green_equilibrium`, `cover_schur_energy`, `tree_resistance_scale`, `kron_trace_loss`).

All `24` proof modules (`Cover.lean`, `Cover/*`, `RegistrySolution.lean`) build with **zero `sorry`, zero custom Lean axioms, and zero `native_decide`**, depending strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `lean/RegistryChallenge.lean` is statement-side Comparator scaffolding containing `14` deliberate `sorry` placeholders.

**Not formalized in Lean:** The path-space Markov-property derivation of the finite first-step cover system, finite thresholds in **Theorem 1.1(2–3)**, high-Kemeny/sparse bounds (**Theorem 1.2** & **Corollary 1.3**), stochastic derivation of the occupation block and full graph-theoretic tree/forest reduction (**Theorem 1.4(1),(4a)**), equality classification for weighted cycles and full unicyclic/forest-decorated case analysis (**Theorem 1.5(2–4)**), and dense regular/expander bounds (**Theorem 1.7**).

## What is in this repository

- `lean/` — Lean 4.35.0 library (`Cover/`, `22` submodules + `Cover.lean`), standalone Palomar challenge and solution (`RegistryChallenge.lean`, `RegistrySolution.lean`), `comparator.json`, `formalization.yaml`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `AUDIT.md`, `AUDIT_NOTES.md`, `WHAT_TO_READ.md`, and verification scripts (`scripts/check.sh`, `scripts/audit.py`, `scripts/kernel_replay.sh`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
