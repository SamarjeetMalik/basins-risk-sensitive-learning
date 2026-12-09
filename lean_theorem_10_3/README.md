# BasinLean

Lean 4 formalization of results for the basin model, including the sharp
asymptotic equality in Theorem 10.3.

## Reproducible build

The Lean version is pinned in `lean-toolchain`. The exact resolved Mathlib and
transitive dependency revisions are recorded in `lake-manifest.json`; retain
that file and do not run `lake update` when reproducing this snapshot.

With Lean/Lake installed through the pinned toolchain, build the complete
project from the repository root:

```sh
lake build
```

The main development is in `BasinLean/Basic.lean`. The principal sharp-limit
result is `BasinLean.theorem103AdmissiblePassageTimeSup_tendsto`.
