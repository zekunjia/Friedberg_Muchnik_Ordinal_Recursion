# Using the library

The toolchain is Lean 4.36.0. The Lake manifest pins Mathlib and its dependencies. With Git and elan installed, run the following commands in the repository root.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The first command downloads precompiled dependencies. You can omit it if you already have them or want to compile them locally.

## Imports

The [main file](Friedberg_Muchnik_Ordinal_Recursion.lean) exports the whole library. To inspect the results in a Lean file, use

```lean
import Friedberg_Muchnik_Ordinal_Recursion

open OrdinalRecursion

#check exists_strongly_incomparable
#check exists_full_support_disagreement
#check exists_pair_for_all_evaluators
#check weak_incomparable_high
#check regularity_and_weak_incomparability
#check AlephOmega.minima
#check AlephOmegaOne.minima
#check AlephOmegaOne.compare
#check AlephOmegaOne.separation
```

## Source index

| Topic | Files |
|---|---|
| Jensen hierarchy and membership | [Hierarchy](Friedberg_Muchnik_Ordinal_Recursion/Hierarchy.lean), [Levels](Friedberg_Muchnik_Ordinal_Recursion/Levels.lean) |
| $\Sigma_1$ definability and reducibility | [Syntax](Friedberg_Muchnik_Ordinal_Recursion/Syntax.lean), [Supports](Friedberg_Muchnik_Ordinal_Recursion/Supports.lean), [Tables](Friedberg_Muchnik_Ordinal_Recursion/Tables.lean) |
| Projectum and cofinalities | [Minima](Friedberg_Muchnik_Ordinal_Recursion/Minima.lean) |
| Strong incomparability and universal relations | [Results](Friedberg_Muchnik_Ordinal_Recursion/Results.lean), [Universal](Friedberg_Muchnik_Ordinal_Recursion/Universal.lean) |
| Weak incomparability and recursive regularity | [RegularSubset](Friedberg_Muchnik_Ordinal_Recursion/RegularSubset.lean), [RegularGraph](Friedberg_Muchnik_Ordinal_Recursion/RegularGraph.lean) |
| Cardinals of $L$ and the two examples | [AlephIndex](Friedberg_Muchnik_Ordinal_Recursion/AlephIndex.lean), [Examples](Friedberg_Muchnik_Ordinal_Recursion/Examples.lean) |
| Weak comparability under $V=L$ | [AlephOmegaOneComparison](Friedberg_Muchnik_Ordinal_Recursion/AlephOmegaOneComparison.lean) |

## Additional checks

```sh
lake env lean scripts/Dependencies.lean
lake env leanchecker --fresh -v Friedberg_Muchnik_Ordinal_Recursion
lake env lean scripts/Replay.lean
```

[Dependencies.lean](scripts/Dependencies.lean) follows the types and bodies of the main proofs. It rejects unexpected axioms and unsafe or partial dependencies. The second command replays the library and its dependencies in a fresh kernel environment. [Replay.lean](scripts/Replay.lean) separately replays the modules in import order and checks that the main declarations are theorems.
