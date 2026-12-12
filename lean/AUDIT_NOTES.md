# Proof notes for the v1.02 paper

## Theorem 1.1(1), equation (1.2)

The comparison selects only `Cover.weighted_feige`. For n ≥ 16 let w be symmetric
and nonnegative with zero diagonal and a positive edge across every nontrivial cut.
Add arbitrary nonnegative holding masses s(x) to the row sums of w to obtain d(x).
With T = ∑ₓ d(x), p = (∑ₓ s(x))/T and L = ln n, the system has a solution.
Every solution satisfies

```text
∑ₓ (d(x)/T) F(V,x) > n/(1−p) · (L−1)/(L+1) · (L − ln(L(L+1)) − 423/1000).
```

The all-missing state obeys F(V,x) = F(V ∖ {x},x) for the starting visit.
The passage from path expectations to the finite equations is outside Lean.
The companion result `weighted_feige_uniform` places the threshold before the
weight and loop quantifiers. The lazy complete-graph calculation and leading
constant are also separate library results.

## Supporting library

- `dirichlet_solve`, `cover_system_exists`, `cover_system_unique`, `cover_first_step` use the finite
  maximum principle for solvability, comparison and uniqueness of the cover system.
  Expanding the Laplacian recovers the discrete first-step equation including self-loops.
- `reversible_hitting`, `weak_pair_resistance`, `weak_commute` show that the skew part of hitting times equals
  the difference of stationary target means. A two-endpoint test voltage bounds effective resistance
  for weakly coupled pairs.
- `caro_wei`, `weakly_coupled_subset` use the fact that removing the closed neighborhood of a minimum-degree vertex
  costs at most `1` in the reciprocal-degree sum, producing the weakly coupled subset.
- `stationary_matthews` uses a comparison function on missing subsets.
  In `euler_gamma_577`, a dyadic lower sum proves `eulerMascheroniConstant > 0.577` by kernel
  reduction.

## Theorem 1.5(1) and Lemma 6.1: weighted cycles

For a single cycle of length at least three with positive resistances and degrees,
`Cover.cycle_cover_minimum` gives existence and the lower bound `(T / T₀) * n(n-1)/2`
for every solution. The separate `cycle_bellman_unique` gives agreement on reachable
missing-set states. Here
`r` is the vector of edge resistances, `T₀ = 2 ∑ (1/r)`, and `T = ∑ d_i` is the sum of full degrees
(including holding masses). `ohwa_indicator` proves that every nonempty reachable missing set on a
cycle has one more vertex than internal edges. `cycle_poisson`, `cycle_voltage`, and `arc_bellman`
construct grounded potentials and assemble the cover system. Reciprocity and the simplex inequality
give the stationary lower bound. Equality classification for weighted cycles sits outside this
formalization.

## Theorem 1.6: rank-one cliques

For positive masses `a` summing to `1`, edge conductance between distinct vertices `i, j` is
`a_i a_j`, and stationary degree is `d_i = a_i(1 - a_i) + s_i` with arbitrary `s_i ≥ 0`.
`coupon_harmonic`, `rank_wait_equations`, `rank_wait_unique`, and `conductance_bellman` identify the
physical cover recursion. `cubic_envelope` uses a quadratic majorant to bound the third moment at
fixed second moment. `clique_gap_nonneg` proves nonnegativity and rigidity of the cubic surplus and
`clique_cover_lower`, `clique_cover_uniform`, and `clique_cover_minimum` prove the printed
quantitative surplus and exact equality iff uniform `a_i = 1/n` and `s_i = 0` for all `n ≥ 3`.

## Lemma 2.1(3), Theorem 1.4(2)/(3)/(4b), and Lemma 6.2: Cover-Green, Kron reduction, and trees

- `cover_green_posdef` assumes that G is symmetric, L is positive semidefinite,
  every vector in the kernel of L is constant, and L G = I − Pᵀ. P must have
  nonnegative entries and row sums one. A zero-sum vector fixed by Pᵀ must be
  zero. For some μ of mass one, Gμ is constant with positive value g.
  Under these hypotheses G is positive definite.
- `green_variational` starts with a positive definite G and Gμ = g1.
  Both μ and the test vector ν have mass one. Then the excess of νᵀGν over g
  is (ν−μ)ᵀG(ν−μ), and equality holds exactly at ν = μ.
- `green_equilibrium` assumes the kernel condition and matrix identity above,
  a nonnegative G with positive diagonal, and a nonnegative stationary μ of
  mass one. It gives a positive constant value for Gμ.
- `cover_schur_energy` expands the energy of the specified occupation block.
  The two bounds assume probability vectors p and ν and a lower bound g on
  the energy of G for every probability vector. For `cover_kron_monotone`
  the correction block Q must be entrywise nonnegative. For `cover_leaf_gain`
  the assumptions on the correction and mass are instead Q(i,j) ≥ q(i)r for
  all i,j and ∑ᵢ ν(i)q(i) = ν(new), summing over the old vertices.
- For k+1 leaves with k ≥ 2, `leaf_peeling` assumes positive lengths summing
  to at most R, mass one and the stated bound for each removal.
  `tree_resistance_scale` gives a separate inequality for positive resistances.
- `kron_trace_loss`, `weighted_kron_trace`, `kron_harmonic_step` give the single-vertex Kron trace formula,
  degree-weighted bound `≤ k/(k+1) (∑ d)^2`, and harmonic induction step assuming the
  shorter bounds, positive reduced traces and Conjecture 9.1's degree-weighted gap.
