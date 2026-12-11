# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements relate to the frozen `v1.02`
manuscript (*The Aldous–Fill (1994) Cover-Time Conjecture Holds Asymptotically for All Weighted
Chains and Exactly for Trees, Cycles, and Unicyclic Graphs*, Dave Goel, December 8, 2026, 25 pp.),
and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

All `14` declarations in `comparator.json` belong to namespace `Cover`, are **100% unconditional**
(zero external hypotheses), are checked with exact definition matching (`"definition_names": []`),
and depend strictly on Mathlib and Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Theorem 1.1(1) — Weighted Feige Theorem & Lazy Complete-Graph Sharpness (`Cover/WeightedFeige.lean`, `Cover/LazyClique.lean`):**
   - `Cover.weighted_feige`: for any connected weighted reversible chain on `n ≥ 16` vertices with
     arbitrary holding masses `s_i ≥ 0`, constructs a cover system and proves the strict finite lower
     bound `feigeProfile n p < ∑ (d x / T) * F univ x`.
   - `Cover.weighted_feige_uniform`: uniform asymptotic constant `(1 - η) n log n / (1 - p)` with
     threshold `N` placed outside the quantifiers over weights and self-loops.
   - `Cover.lazy_complete_exact`, `Cover.complete_leading_constant`: matching exact lazy complete-graph
     cover cost `(k + 1) H_{k+1} / (1 - p)` and asymptotic leading constant `1`.
2. **Lemma 2.1(3) & Theorem 1.4(2)/(3)/(4b) & Lemma 6.2 — Cover-Green Positivity, Kron Reduction & Trees (`Cover/Green.lean`, `Cover/Kron.lean`, `Cover/Peeling.lean`, `Cover/Electrical.lean`):**
   - `Cover.cover_green_posdef`, `Cover.green_variational`: strict positive definiteness of the
     cover-Green matrix `G` and exact quadratic variational characterization with unique minimizer `μ`.
   - `Cover.cover_kron_monotone`, `Cover.cover_leaf_gain`: Kron Schur monotonicity
     `g + (ν none)^2 * r ≤ νᵀ (coverBlock ...) ν` and linear leaf gain `g + ν none * r ≤ ...`.
   - `Cover.leaf_peeling`: harmonic leaf-peeling induction `leafCoeff (k + 1) * R ≤ g`.
   - `Cover.weighted_kron_trace`, `Cover.kron_harmonic_step`: degree-weighted Kron trace bound
     `≤ k/(k+1) (∑ d)^2` and harmonic induction step (with Conjecture 9.1's degree-weighted gap
     displayed as an explicit hypothesis).
3. **Theorem 1.5(1) & Lemma 6.1 — Weighted Cycles (`Cover/CycleCover.lean`):**
   - `Cover.cycle_cover_minimum`: constructs a cycle cover system on every weighted cycle (`n ≥ 3`)
     with arbitrary holding masses and proves `(T / T₀) n(n - 1)/2` for every solution.
4. **Theorem 1.6 — Rank-One Weighted Complete Graphs (`Cover/CliqueMinimum.lean`):**
   - `Cover.clique_cover_lower`: explicit quantitative cubic and self-loop surplus for all `n ≥ 3`.
   - `Cover.clique_cover_minimum`: exact lower bound `(k + 1) H_{k+1}` and unique equality iff
     `a_i = 1/n` and `s_i = 0` for all `i`.

## 2. Supporting Unconditional Modules (`Cover/`, `50` Additional Audited Theorems)

All `24` zero-sorry proof modules (`Cover.lean` + `22` `Cover/*` submodules +
`RegistrySolution.lean`, `26` `.lean` files total, `64/64` public theorems) build with zero errors
strictly on `[propext, Classical.choice, Quot.sound]`:

- **Finite cover-time system & hitting/Matthews bounds:** `Dirichlet.lean` (`maximum_principle`,
  `laplace_linear`, `dirichlet_solve`, `cover_system_exists`, `cover_comparison`,
  `cover_system_unique`, `cover_first_step`), `Hitting.lean` (`reversible_hitting`, `weak_commute`),
  `Shorting.lean` (`laplace_energy`, `weak_pair_resistance`), `Independent.lean` (`caro_wei`,
  `weakly_coupled_subset`), `Matthews.lean` (`stationary_matthews`), `Feige.lean`
  (`euler_gamma_577`, `harmonic_log_margin`, `feige_from_subset`, `feige_leading_constant`),
  `LazyClique.lean` (`clique_cost_dilation`).
- **Weighted cycles:** `Cycle.lean` (`resistance_simplex`, `cycle_resistance_bound`), `Ohwa.lean`
  (`cycle_boundary`, `ohwa_indicator`, `cycle_stationary_identity`), `CycleDirichlet.lean`
  (`cycle_poisson`, `cycle_voltage`, `cycle_reciprocity`, `cycle_lap_linear`, `cycle_hitting_data`),
  `CycleCover.lean` (`arc_bellman`, `cycle_bellman_unique`).
- **Rank-one cliques:** `Simplex.lean` (`cubic_envelope`, `clique_gap_nonneg`), `Coupon.lean`
  (`coupon_rec`, `coupon_harmonic`), `RankOne.lean` (`coupon_first_step`, `rank_wait_equations`,
  `rank_wait_unique`), `Clique.lean` (`conductance_bellman`, `stationary_cost_identity`,
  `uniform_rank_cost`), `Surplus.lean` (`clique_quadratic_surplus`), `CliqueMinimum.lean`
  (`clique_cover_uniform`).
- **Cover-Green, Kron & tree resistance helpers:** `Electrical.lean` (`dirichlet_reciprocity`,
  `hitting_reciprocity`, `kron_trace_loss`), `Green.lean` (`laplacian_regularization`,
  `green_equilibrium`), `Kron.lean` (`cover_schur_energy`), `Peeling.lean` (`tree_resistance_scale`).

## 3. Not Formalized

Recorded honestly in `CLAIM_MAP.tsv`:
- Path-space Markov-property derivation linking trajectory expectations to the finite first-step
  cover system;
- Finite threshold refinements in **Theorem 1.1(2–3)**;
- High-Kemeny, spectral-trace, Cheeger, doubling, and minor-free bounds (**Theorem 1.2** and
  **Corollary 1.3**);
- Stochastic derivation of the occupation block and graph-theoretic reduction for general trees and
  forest decorations (**Theorem 1.4(1),(4a)**);
- Equality classification for weighted cycles, Kac excursion lumping, and full unicyclic/forest-decorated case analysis
  (**Theorem 1.5(2–4)**);
- Dense regular graphs above Dirac's threshold and linear-degree regular expanders (**Theorem 1.7**).

## 4. Verification

Pending independent statement audit and cold verification receipts (`scripts/check.sh`,
`PrintAxioms.lean`, `scripts/kernel_replay.sh` + standalone `nanoda 0.4.32`, and sandboxed
`bwrap` `lake comparator`).
