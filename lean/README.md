# A finite weighted Feige bound for the cover-time equations

The paper's link is on the [front page of this repository](../README.md#paper).

The single comparison target, [`Cover.weighted_feige`](RegistryChallenge.lean),
is the finite part of Theorem 1.1(1), equation (1.2). For n ≥ 16, the conductances
are symmetric, nonnegative and zero on the diagonal, and every nontrivial cut
has a positive edge. The holding masses are arbitrary and nonnegative.
The finite system has a solution. Every solution satisfies the strict bound in
the [proof guide](WHAT_TO_READ.md#the-finite-bound), with the starting visit
counted at time zero.

The paper bounds the expected cover time. Passing from random paths to the
finite equations is outside Lean. The uniform asymptotic bound and the
lazy complete-graph example are among 63 further audited library declarations
outside this comparison. The [claim map](CLAIM_MAP.tsv) and
[proof notes](AUDIT_NOTES.md) describe the library's scope.

## How to verify

From this directory with the pinned Lean and Mathlib v4.35.0, run

```sh
bash scripts/check.sh
```

This builds the library and comparison inputs, checks the frozen statements and
compares the axiom reports for all 64 mapped declarations with [AUDIT.md](AUDIT.md).
The final line is `PASS Build, source scan and mapped declaration audit.`

For the separate single-theorem statement comparison, run

```sh
lake comparator --config=comparator.json
```

A successful comparison prints `Your solution is okay!` The challenge contains
one deliberate `sorry` for the statement. The proof is in
[Cover/WeightedFeige.lean](Cover/WeightedFeige.lean), imported by
[RegistrySolution.lean](RegistrySolution.lean).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
