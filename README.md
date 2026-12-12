# A finite weighted Feige bound for the cover-time equations

**Author** Dave Goel

The [Lean comparison](lean/RegistryChallenge.lean) selects one result, **`Cover.weighted_feige`**,
the finite inequality in Theorem 1.1(1), equation (1.2), page 2.
It proves that the finite cover-time equations have a solution and gives a strict
lower bound for the stationary average of **every** solution.

For a set V of n ≥ 16 vertices, take symmetric nonnegative conductances w with
zero diagonal and a positive edge across every nontrivial cut. Give each vertex
an arbitrary nonnegative holding mass s(x). Set d(x) = ∑ᵧ w(x,y) + s(x),
T = ∑ₓ d(x), p = (∑ₓ s(x))/T and L = ln n. Then

```text
∑ₓ (d(x)/T) F(V,x) > n/(1−p) · (L−1)/(L+1) · (L − ln(L(L+1)) − 423/1000).
```

F(S,x) is the value at x with S still to visit. The equation
F(V,x) = F(V ∖ {x},x) counts the time-zero visit.
The paper bounds the expected cover time. Passing from random paths to the
finite equations is outside Lean.

The [proof library](lean/Cover/) contains 64 audited declarations. The other 63
include the uniform asymptotic consequence, the lazy complete-graph example,
weighted cycles, rank-one cliques and auxiliary matrix and induction results.
The [guide](lean/WHAT_TO_READ.md) explains their hypotheses and the limits of
the formalization. See [verification instructions](lean/README.md) and the
[claim map](lean/CLAIM_MAP.tsv).

## Paper

*The Aldous–Fill (1994) Cover-Time Conjecture Holds Asymptotically for All Weighted
Chains and Exactly for Trees, Cycles, and Unicyclic Graphs*, Dave Goel.
[Paper archive](https://doi.org/10.5281/zenodo.24985184) ·
[v1.02](https://doi.org/10.5281/zenodo.24985185) ·
[Hexagon](https://hexagonmath.org/2612.00837)

## Repository contents

- `lean/` contains the Lean 4.35.0 sources, challenge, comparison configuration,
  metadata, verification scripts and proof documentation.
- `.github/workflows/` contains the Palomar preflight workflow.
- `LICENSE` and `NOTICE` give the Apache 2.0 license and attribution.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
