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
#check OrderType.length_eq_orderType
#check recCof_isLeast
#check weak_incomparable_high
#check regularity_and_weak_incomparability
#check AlephOmega.minima
#check AlephOmegaOne.minima
#check AlephOmegaOne.compare
#check AlephOmegaOne.separation
#check Splitting.complete_degree_splits
#check Splitting.split_above_half_jump
#check Splitting.degree_splitting_iff
#check Splitting.diagonal_splitting_of_collection
#check Splitting.diagonal_finite_cover
#check Splitting.finite_cover_of_many_one_complete
#check Splitting.diagonal_nonregular
#check Splitting.exists_nonregular_complete_set
#check Splitting.diagonal_partitions_above_half_jump
#check Splitting.diagonal_realizes_splitting_iff
#check Splitting.diagonal_realizes_splitting_above_half_jump
#check Splitting.regular_realizes_splitting_iff
#check Splitting.Numerical.degree_range
#check Splitting.numerical_representatives
#check Splitting.Numerical.above_half
#check Splitting.Friedman.diagonal_realizes_splitting
#check Splitting.Friedman.intermediate
#check Splitting.Friedman.three_partitions
#check Splitting.Friedman.intermediate_with_three_partitions
#check Splitting.Friedman.three_partitions_with_dichotomy
#check Splitting.exists_partition_realizing_splitting_iff
#check Splitting.realization_iff
#check Splitting.partition_degrees_iff_positive
#check Splitting.prescribed_by_families_iff
#check Splitting.low_partition_iff
```

Let `β` be a nonzero limit ordinal. For `γ ≤ β`, `recCof_isLeast` shows that allowing cofinal Σ₁ maps into `γ` with domains up to `β` gives the same least domain as restricting to domains up to `γ`. The identity on `γ` witnesses the bound. For `γ < β` its graph is defined by `x = y ∧ x ∈ γ` with parameter `γ`. For `γ = β` it is equality restricted to the ordinals of `S_β`.

Suppose `sigmaOneCof β < projectum β` and `projectumCof β < projectum β`. For `P ∈ S_β` with `P ⊆ β∗`, `OrderType.length_eq_orderType` identifies `OrderType.length P` with the order type of the ordinals in `P` under `<`. The lift accounts for the higher universe of the subtype of ordinals in `P`. In Mathlib, `open scoped Ordinal` makes `typeLT α` available as notation for `Ordinal.type (α := α) (· < ·)`.

## Source index

The links show paths relative to the [Friedberg_Muchnik_Ordinal_Recursion](Friedberg_Muchnik_Ordinal_Recursion/) source directory. A path such as
`Regular/Actions` corresponds to the Lean import `Friedberg_Muchnik_Ordinal_Recursion.Regular.Actions`.
Declarations live in the `OrdinalRecursion` namespace and its subnamespaces.

| Topic | Files |
|---|---|
| Jensen levels and membership | [Jensen/Hierarchy](Friedberg_Muchnik_Ordinal_Recursion/Jensen/Hierarchy.lean), [Jensen/Levels](Friedberg_Muchnik_Ordinal_Recursion/Jensen/Levels.lean) |
| Formulas and definable relations | [Definability/Syntax](Friedberg_Muchnik_Ordinal_Recursion/Definability/Syntax.lean), [Definability/Strict](Friedberg_Muchnik_Ordinal_Recursion/Definability/Strict.lean), [Reducibility/Tables](Friedberg_Muchnik_Ordinal_Recursion/Reducibility/Tables.lean) |
| Oracle supports and reducibility | [Reducibility/Supports](Friedberg_Muchnik_Ordinal_Recursion/Reducibility/Supports.lean), [Reducibility/Reductions](Friedberg_Muchnik_Ordinal_Recursion/Reducibility/Reductions.lean), [Reducibility/Variants](Friedberg_Muchnik_Ordinal_Recursion/Reducibility/Variants.lean) |
| Definable maps, projectum and cofinalities | [Recursion/OrdinalGraphs](Friedberg_Muchnik_Ordinal_Recursion/Recursion/OrdinalGraphs.lean), [Recursion/Minima](Friedberg_Muchnik_Ordinal_Recursion/Recursion/Minima.lean), [Recursion/Threshold](Friedberg_Muchnik_Ordinal_Recursion/Recursion/Threshold.lean) |
| Order type and the full support criterion | [OrderType/Enumeration](Friedberg_Muchnik_Ordinal_Recursion/OrderType/Enumeration.lean), [OrderType/Cardinal](Friedberg_Muchnik_Ordinal_Recursion/OrderType/Cardinal.lean) |
| Universal relations and their codes | [Eval/Universal](Friedberg_Muchnik_Ordinal_Recursion/Eval/Universal.lean), [Eval/FixedPoint](Friedberg_Muchnik_Ordinal_Recursion/Eval/FixedPoint.lean), [Eval/Diagonal](Friedberg_Muchnik_Ordinal_Recursion/Eval/Diagonal.lean) |
| Strong incomparability and positive inputs | [Results](Friedberg_Muchnik_Ordinal_Recursion/Results.lean), [Endpoints](Friedberg_Muchnik_Ordinal_Recursion/Endpoints.lean) |
| Weak incomparability and recursive regularity | [Regular/Subset](Friedberg_Muchnik_Ordinal_Recursion/Regular/Subset.lean), [Regular/Graph](Friedberg_Muchnik_Ordinal_Recursion/Regular/Graph.lean) |
| Cardinals of $L$ and the constructibility assumption | [Examples/AlephOmega/Cardinal](Friedberg_Muchnik_Ordinal_Recursion/Examples/AlephOmega/Cardinal.lean), [Examples/AlephOmegaOne/Small](Friedberg_Muchnik_Ordinal_Recursion/Examples/AlephOmegaOne/Small.lean), [Examples/AlephIndex](Friedberg_Muchnik_Ordinal_Recursion/Examples/AlephIndex.lean) |
| Cofinalities, weak comparison and separation | [Examples/AlephOmega/Cofinalities](Friedberg_Muchnik_Ordinal_Recursion/Examples/AlephOmega/Cofinalities.lean), [Examples/AlephOmegaOne/Comparison](Friedberg_Muchnik_Ordinal_Recursion/Examples/AlephOmegaOne/Comparison.lean), [Examples/Separation](Friedberg_Muchnik_Ordinal_Recursion/Examples/Separation.lean) |

### Following the proofs

Start with [Results](Friedberg_Muchnik_Ordinal_Recursion/Results.lean). The case split compares `sigmaOneCof β` and `projectumCof β` with `projectum β`.

- **Both cofinalities strictly below the projectum.** [Recursion/Threshold](Friedberg_Muchnik_Ordinal_Recursion/Recursion/Threshold.lean) defines `theta β` and `kappa β`.
  When `theta β ≤ kappa β`, follow [Short/Machine/Solution](Friedberg_Muchnik_Ordinal_Recursion/Short/Machine/Solution.lean) and [Short/Run/Consequences](Friedberg_Muchnik_Ordinal_Recursion/Short/Run/Consequences.lean).
  When `kappa β < theta β`, [Long/Run/Existence](Friedberg_Muchnik_Ordinal_Recursion/Long/Run/Existence.lean) constructs the run and [Long/Run/Consequences](Friedberg_Muchnik_Ordinal_Recursion/Long/Run/Consequences.lean) proves the disagreement.
  Both branches use the priority arguments in [Priority/Short](Friedberg_Muchnik_Ordinal_Recursion/Priority/Short.lean) and [Priority/Disagreement](Friedberg_Muchnik_Ordinal_Recursion/Priority/Disagreement.lean), respectively.
- **Cofinality at least the projectum.** When `projectum β ≤ sigmaOneCof β`, [HighOrdinal/Solution](Friedberg_Muchnik_Ordinal_Recursion/HighOrdinal/Solution.lean) proves weak incomparability.
- **Recursively regular projectum.** When `projectumCof β = projectum β`, [Regular/Subset](Friedberg_Muchnik_Ordinal_Recursion/Regular/Subset.lean) obtains two weakly incomparable subsets of `projectum β`.
  For `sigmaOneCof β < projectum β`, the proof starts with `Regular.Setting` in [Regular/Actions](Friedberg_Muchnik_Ordinal_Recursion/Regular/Actions.lean) and concludes in [Regular/Solution](Friedberg_Muchnik_Ordinal_Recursion/Regular/Solution.lean).
  For `sigmaOneCof β = projectum β` and `projectum β < sigmaOneCof β`, see [EqualCase/Solution](Friedberg_Muchnik_Ordinal_Recursion/EqualCase/Solution.lean) and [OrdinalSubset/Solution](Friedberg_Muchnik_Ordinal_Recursion/OrdinalSubset/Solution.lean), respectively.

## Splitting

Start with [SacksSplitting](Friedberg_Muchnik_Ordinal_Recursion/Splitting/SacksSplitting.lean) for the complete degree and the criterion for partitioning the diagonal. [Criteria](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Criteria.lean) defines `NontrivialDegreeSplitting h A X` for two enumerable sets of strictly smaller degrees whose join has the degree of `A`. The predicate `RealizesNontrivialSplitting h A X` additionally requires that the two sets partition `A`. In [Partition](Friedberg_Muchnik_Ordinal_Recursion/Splitting/Partition.lean), `Partition A X` includes enumerability of both parts. [ThreePartitions](Friedberg_Muchnik_Ordinal_Recursion/Splitting/ThreePartitions.lean) defines `IncomparablePartitionWithSmallerJoin` for a partition into incomparable parts whose join has degree strictly below that of the original set.

The following modules are in [Splitting](Friedberg_Muchnik_Ordinal_Recursion/Splitting/).

| Topic | Modules |
| --- | --- |
| Universal diagonal, degree join and half-jump | `Diagonal`, `Join`, `HalfJump`, `Degrees` |
| Regular representatives and splitting under Σ₁-Collection | `Representative`, `RegularSplitting`, `Cover` |
| Partitions with prescribed degrees | `PartitionBound`, `Prescribed`, `Modify` |
| When a partition of a given set realizes a nontrivial degree splitting | `Permissions`, `Criteria`, `Deletion`, `FamilyDegrees` |
| The constructible cardinals and cofinalities at the Friedman ordinal | `FriedmanOrdinal`, `FriedmanCalibration` |
| Short supports and enumerations | `SupportEnumeration`, `ShortGraphs`, `SmallEnumeration` |
| Splitting when Σ₁-cofinality is less than the projectum | `LowPriority`, `LowLong`, `SacksSplitting` |
| Splitting when the projectum is at most Σ₁-cofinality and Σ₁-cofinality is less than β | `ProjectumOmega`, `ReportJoint`, `LongSplitting` |
| Prediction and transfinite recursion | `Prediction`, `Transfinite`, `PartialRun`, `SmallRecursion` |
| The strong degrees above the half-jump at projectum and cofinality ω | `NumericalRange`, `RelativeSplitting`, `NumericalSplitting` |
| Matrices, splitting and join-irreducibility at the Friedman ordinal | `FriedmanRealization`, `FriedmanVerification`, `BalanceComplete`, `FriedmanSplitting` |
| Partitions, permitted colors and levels | `LowPrescribed`, `ThreePartitions`, `LevelRowDecode`, `LevelSplitting` |

## Additional checks

```sh
lake env lean scripts/Dependencies.lean
lake env leanchecker --fresh -v Friedberg_Muchnik_Ordinal_Recursion
lake env lean scripts/Replay.lean
lake shake --add-public
```

[Dependencies.lean](scripts/Dependencies.lean) follows the types and bodies of the main proofs. It rejects unexpected axioms and unsafe or partial dependencies. It also checks that the proofs use the constructions for the relevant cofinality cases and that the unconditional example is independent of `AlephOmegaOne.Constructible`. The second command replays the library and its dependencies in a fresh kernel environment. [Replay.lean](scripts/Replay.lean) separately replays the modules in import order and checks that the main declarations are theorems.

When `lake shake` suggests adding a direct import, `--add-public` makes that import public if the module was already reachable through public imports. The separate `--keep-public` option preserves all existing public imports. The main file explicitly re-exports [Examples/Separation](Friedberg_Muchnik_Ordinal_Recursion/Examples/Separation.lean) so that a single import includes both examples.
