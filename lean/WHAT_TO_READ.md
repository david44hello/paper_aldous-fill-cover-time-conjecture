# A finite weighted Feige bound for the cover-time equations

The [challenge](RegistryChallenge.lean) compares only `Cover.weighted_feige` with
[its proof](Cover/WeightedFeige.lean). This is the finite inequality in Theorem
1.1(1), equation (1.2), page 2 of the [v1.02 paper](https://doi.org/10.5281/zenodo.24985185).

## The finite bound

On a set V of n ≥ 16 vertices, take symmetric nonnegative conductances w with
zero diagonal. Every nonempty proper subset must have a positive edge to its
complement. The holding masses s(x) are arbitrary nonnegative real numbers.
They enter the full degree d(x) = ∑ᵧ w(x,y) + s(x). Put T = ∑ₓ d(x),
p = (∑ₓ s(x))/T and L = ln n. The stationary weight of x is d(x)/T, so p
is the stationary average holding probability.

F(S,x) denotes the value at x when S is the set still to visit before counting x.
The [finite equations](Cover/Dirichlet.lean) set F(∅,x) = 0. For nonempty S
they impose

- F(S,x) = F(S ∖ {x},x) if x belongs to S.
- ∑ᵧ w(x,y)(F(S,x) − F(S,y)) = d(x) otherwise.

Thus F(V,x) counts the starting visit at time zero. The theorem proves that
a solution exists and **every** solution satisfies

```text
∑ₓ (d(x)/T) F(V,x) > n/(1−p) · (L−1)/(L+1) · (L − ln(L(L+1)) − 423/1000).
```

The paper bounds the expected cover time. Passing from random paths to the
finite equations is outside Lean. Within the finite system the proof finds
at least n/(L(L+1)) light, weakly coupled vertices. A resistance estimate
controls round trips.
A difference of potentials accounts for the direction of each hitting time.
The stationary Matthews argument and a strict harmonic estimate then give the bound.

## Library scope

The [claim map](CLAIM_MAP.tsv) retains all 64 audited declarations. The 63 outside
the comparison include uniqueness of the finite solution, the uniform asymptotic
deduction, the lazy complete-graph example, weighted cycles and rank-one cliques.
See the [proof notes](AUDIT_NOTES.md) for their scope and the assumptions on the
Green matrix, both mass-one vectors and the induction steps. The degree-weighted
gap in Conjecture 9.1 remains a hypothesis.

The unmapped rows identify the path-space step, Theorem 1.1(2–3), Theorem 1.2,
Corollary 1.3, Theorem 1.4(1) and (4a), the equality classification in
Theorem 1.5(1), Theorem 1.5(2–4) and Theorem 1.7.

## Verification

The [instructions](README.md#how-to-verify) distinguish the 64-declaration audit
from the one-theorem comparison. The statement file has one deliberate `sorry`.
The proof modules and `RegistrySolution.lean` have none. The [audit](AUDIT.md)
lists only `propext`, `Classical.choice` and `Quot.sound`.

### Unchanged proof library

The original Lean 4.35.0 build and axiom checks passed for all 64 declarations.
Module replay with `leanchecker` covered 22 submodules and the declaration-free
parent. The export covered 141 safe names, with one unsafe or partial declaration
handled only in native replay. Its 41,598 records passed six checker runs.

| Export checker | Mode | Reported count |
|---|---|---:|
| leanchecker | --from-export | No count printed |
| leanchecker-paranoid | --from-export | No count printed |
| lean4lean | --import | 41,595 |
| bundled NanoDa | export | 43,480 |
| con-leche | --verified | 41,598 |
| con-ron | --verified | 41,598 |

The counts follow each tool's reporting convention. The export SHA-256 is
`5423b030ec5efa2699d7908b77634561e87dfa6f75fbaedeeb23cb0eb88af920`.

### Statement comparison

The [configuration](comparator.json) selects only `Cover.weighted_feige`.
A clean build with Lean 4.35.0 passed with linter warnings and the one
intentional challenge placeholder. The audit matched all 64 declarations
in eight mapped rows. Six rows have no mapped declaration.

All three comparisons accepted the finite theorem.

| Configuration | Checks on the solution |
|---|---|
| Standard | Lean default |
| External | Standalone NanoDa 0.4.32 and Lean default |
| Paranoid | Lean paranoid, lean4lean (29,157), bundled NanoDa, con-leche and con-ron (each 29,160 in verified mode), and Lean default |

The numbers in parentheses count declarations reported for the selected
solution and its dependencies. Bundled and standalone NanoDa are two runs of
one implementation. The external comparison is separate from the six
whole-library export checks above.

For a negative control, a separate copy of the challenge changed the threshold
from 16 to 17. That copy compiled. Comparator rejected the statement mismatch
at `Cover.weighted_feige` with exit code 1.

Comparator compares Lean statements and their definitions. The
[claim map](CLAIM_MAP.tsv) records the correspondence to the paper.
