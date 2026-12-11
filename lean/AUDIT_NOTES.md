# Proof notes for the frozen v1.02 paper

The Lean library formalizes the paper's explicit weighted Feige inequality for all `n ≥ 16`, the
uniform asymptotic leading constant, the weighted-cycle lower bound with arbitrary self-loops, the
quantitative rank-one clique bound with its unique equality case, and the Cover-Green / Schur-Kron /
leaf-peeling engines. The formalization uses the finite first-step characterization of expected
cover time and proves in Lean that the general finite system has a unique solution; the connection
from a path-space expectation to its first-step equations uses the standard Markov property and sits
outside the formalization.

## Theorem 1.1(1): all weighted chains

For `n` vertices, write `L = log n` and let `p` be the stationary probability of taking a self-loop.
The strict finite lower bound is `n/(1-p) * (L-1)/(L+1) * (L - log(L(L+1)) - 0.423)`.
`Cover.weighted_feige` starts from symmetric nonnegative edge conductances, zero diagonal,
nonnegative holding masses, and a positive edge across every nontrivial cut, constructs the cover
system, and proves the inequality for every solution. `Cover.weighted_feige_uniform` places the
threshold in `n` before the quantifiers over weights and loops, so `p` may vary with `n` and
approach `1`. `Cover.lazy_complete_exact` and `Cover.complete_leading_constant` give the matching
lazy complete-graph sharpness example.

- `dirichlet_solve`, `cover_system_exists`, `cover_system_unique`, `cover_first_step`: finite
  maximum principle gives solvability, comparison, and uniqueness for the cover system, and
  expanding the Laplacian recovers the discrete first-step equation including self-loops.
- `reversible_hitting`, `weak_pair_resistance`, `weak_commute`: skew part of hitting times equals
  the difference of stationary target means; a two-endpoint test voltage bounds effective resistance
  for weakly coupled pairs.
- `caro_wei`, `weakly_coupled_subset`: removing the closed neighborhood of a minimum-degree vertex
  costs at most `1` in the reciprocal-degree sum, producing the weakly coupled subset.
- `stationary_matthews`, `euler_gamma_577`: lower comparison function on missing subsets yields the
  stationary Matthews bound; a dyadic lower sum proves `eulerMascheroniConstant > 0.577` by kernel
  reduction.

## Theorem 1.5(1) and Lemma 6.1: weighted cycles

`Cover.cycle_cover_minimum` constructs a cycle cover cost and proves uniqueness on all reachable
missing-set states via `cycle_bellman_unique`, proving the lower bound `(T / T₀) * n(n-1)/2` where
`r` is the vector of edge resistances, `T₀ = 2 ∑ (1/r)`, and `T = ∑ d_i` is the sum of full degrees
(including holding masses). `ohwa_indicator` proves that every nonempty reachable missing set on a
cycle has one more vertex than internal edges; `cycle_poisson`, `cycle_voltage`, and `arc_bellman`
construct grounded potentials and assemble the cover system; reciprocity and the simplex inequality
give the stationary lower bound. Equality classification for weighted cycles sits outside this
formalization.

## Theorem 1.6: rank-one cliques

For positive masses `a` summing to `1`, edge conductance between distinct vertices `i, j` is
`a_i a_j`, and stationary degree is `d_i = a_i(1 - a_i) + s_i` with arbitrary `s_i ≥ 0`.
`coupon_harmonic`, `rank_wait_equations`, `rank_wait_unique`, and `conductance_bellman` identify the
physical cover recursion; `cubic_envelope` uses a quadratic majorant to bound the third moment at
fixed second moment; `clique_gap_nonneg` proves nonnegativity and rigidity of the cubic surplus; and
`clique_cover_lower`, `clique_cover_uniform`, and `clique_cover_minimum` prove the printed
quantitative surplus and exact equality iff uniform `a_i = 1/n` and `s_i = 0` for all `n ≥ 3`.

## Lemma 2.1(3), Theorem 1.4(2)/(3)/(4b), and Lemma 6.2: Cover-Green, Kron reduction, and trees

- `cover_green_posdef`, `green_equilibrium`, `green_variational`: strict positive definiteness from
  the finite Dynkin identity `L * G = 1 - Pᵀ`, symmetry, Laplacian kernel, stochasticity, and
  equilibrium hypotheses, together with the exact quadratic remainder and unique minimizer `μ`.
- `cover_schur_energy`, `cover_kron_monotone`, `cover_leaf_gain`: Schur-complement energy after
  adding a vertex, squared-mass Kron monotonicity, and linear leaf gain.
- `leaf_peeling`, `tree_resistance_scale`: harmonic induction from shorter-tree bounds and
  resistance-to-trace scaling.
- `kron_trace_loss`, `weighted_kron_trace`, `kron_harmonic_step`: single-vertex Kron trace formula,
  degree-weighted bound `≤ k/(k+1) (∑ d)^2`, and harmonic induction step with Conjecture 9.1's
  degree-weighted gap displayed as an explicit hypothesis.
