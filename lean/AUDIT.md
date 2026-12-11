# Kernel axiom audit

Lean reported dependencies for 64 distinct declarations in 8 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 6.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Cover.arc_bellman` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.caro_wei` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.clique_cost_dilation` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.clique_cover_lower` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.clique_cover_minimum` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.clique_cover_uniform` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.clique_gap_nonneg` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.clique_quadratic_surplus` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.complete_leading_constant` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.conductance_bellman` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.coupon_first_step` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.coupon_harmonic` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.coupon_rec` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cover_comparison` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cover_first_step` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cover_green_posdef` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cover_kron_monotone` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cover_leaf_gain` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cover_schur_energy` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cover_system_exists` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cover_system_unique` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cubic_envelope` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cycle_bellman_unique` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cycle_boundary` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cycle_cover_minimum` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cycle_hitting_data` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cycle_lap_linear` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cycle_poisson` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cycle_reciprocity` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cycle_resistance_bound` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cycle_stationary_identity` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.cycle_voltage` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.dirichlet_reciprocity` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.dirichlet_solve` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.euler_gamma_577` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.feige_from_subset` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.feige_leading_constant` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.green_equilibrium` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.green_variational` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.harmonic_log_margin` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.hitting_reciprocity` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.kron_harmonic_step` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.kron_trace_loss` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.laplace_energy` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.laplace_linear` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.laplacian_regularization` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.lazy_complete_exact` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.leaf_peeling` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.maximum_principle` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.ohwa_indicator` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.rank_wait_equations` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.rank_wait_unique` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.resistance_simplex` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.reversible_hitting` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.stationary_cost_identity` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.stationary_matthews` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.tree_resistance_scale` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.uniform_rank_cost` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.weak_commute` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.weak_pair_resistance` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.weakly_coupled_subset` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.weighted_feige` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.weighted_feige_uniform` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Cover.weighted_kron_trace` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
