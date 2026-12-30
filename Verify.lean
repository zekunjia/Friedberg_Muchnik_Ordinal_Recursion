import Friedberg_Muchnik_Ordinal_Recursion
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let trusted := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut origins : NameSet := {}
  let mut dependencies : NameSet := {}
  let mut checked : Nat := 0
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    let origin := env.header.moduleNames[idx.toNat]!
    if (`Friedberg_Muchnik_Ordinal_Recursion).isPrefixOf origin then
      origins := origins.insert origin
      checked := checked + 1
      for dep in ← collectAxioms decl do
        if !trusted.contains dep then
          throwError "Unexpected axiom {dep} used by {decl} from {origin}"
        dependencies := dependencies.insert dep
  if checked == 0 then throwError "Empty audit"
  let dir := System.FilePath.mk "Friedberg_Muchnik_Ordinal_Recursion"
  let mut sources : Nat := 0
  for path in ← dir.walkDir do
    if path.extension != some "lean" then continue
    if (← path.metadata).type != .file then continue
    let mod := (path.withExtension "").components.foldl Name.str Name.anonymous
    unless env.header.moduleNames.contains mod do
      throwError "Module missing from the root import: {mod}"
    sources := sources + 1
  logInfo m!"All {sources} local submodules imported. Checked {checked} declarations \
    from {origins.toList.length} modules. Axioms used: {dependencies.toList}"

open OrdinalRecursion

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``Splitting.join_le_iff,
      ``Splitting.le_join_iff,
      ``Splitting.diagonal_complete,
      ``Splitting.diagonal_nonrecursive,
      ``Splitting.exists_half_jump,
      ``Splitting.strong_join_iff_positive,
      ``Splitting.collection_iff,
      ``Splitting.regular_partition,
      ``Splitting.regular_representative,
      ``Splitting.diagonal_finite_cover,
      ``Splitting.finite_cover_of_many_one_complete,
      ``Splitting.diagonal_nonregular,
      ``Splitting.exists_nonregular_complete_set,
      ``Splitting.necessary_of_diagonal_realizes_splitting,
      ``Splitting.exists_partition_realizing_splitting_iff,
      ``Splitting.realization_iff,
      ``Splitting.deletion_iff,
      ``Splitting.exists_unbounded_zero_region,
      ``Splitting.nontrivial_splitting_iff_exists_representative,
      ``Splitting.exists_partition_realizing_splitting,
      ``Splitting.regular_avoidance,
      ``Splitting.regular_realizes_splitting_iff,
      ``Splitting.full_projectum_realizes_splitting_iff,
      ``Splitting.degree_splitting_iff,
      ``Splitting.complete_degree_splits_of_collection,
      ``Splitting.diagonal_splitting_of_collection,
      ``Splitting.split_of_joint_test,
      ``Splitting.prescribe_on_diagonal,
      ``Splitting.diagonal_tame_partition,
      ``Splitting.exists_tame_partition,
      ``Splitting.modify_diagonal,
      ``Splitting.partition_below_weak_oracle,
      ``Splitting.realize_splitting_on_diagonal,
      ``Splitting.diagonal_partitions_above_half_jump,
      ``Splitting.omit_tail,
      ``Splitting.split_of_projectum_rows,
      ``Splitting.split_of_cofinality_rows,
      ``Splitting.union_family_equivalent,
      ``Splitting.offers_iff,
      ``Splitting.Partition.families,
      ``Splitting.Friedman.projectum_eq,
      ``Splitting.Friedman.sigmaOneCof_eq,
      ``Splitting.Friedman.kappa_eq,
      ``Splitting.Friedman.theta_eq,
      ``Splitting.Friedman.projectumCof_eq,
      ``Splitting.modify,
      ``Splitting.modify_partition,
      ``Splitting.partition_families_iff,
      ``Splitting.family_represented,
      ``Splitting.exists_partition_realizing_splitting_iff_families,
      ``Splitting.partition_degrees_iff_positive,
      ``Splitting.prescribed_by_families_iff,
      ``Splitting.Represents.union,
      ``Splitting.diagonal_partition_below_half_jump,
      ``Splitting.Friedman.regular_zero,
      ``Splitting.Friedman.decoder,
      ``Splitting.Friedman.pressing,
      ``Splitting.low_partition_iff,
      ``Splitting.exists_partition_realizing_splitting_iff_low_cover,
      ``Splitting.high_select,
      ``Splitting.OmegaRun.certified_run,
      ``Splitting.OmegaRun.enumeration,
      ``Splitting.projectum_omega_split,
      ``Splitting.diagonal_realizes_splitting_of_projectum_omega,
      ``Splitting.complete_degree_splits_of_projectum_omega,
      ``Splitting.diagonal_realizes_splitting_iff_of_projectum_omega,
      ``Splitting.Friedman.least_nonzero,
      ``Splitting.Friedman.refine_split,
      ``Splitting.Friedman.bound_function,
      ``Splitting.strict_select,
      ``Splitting.Priority.projectum_delay,
      ``Splitting.split_of_omega_listing,
      ``Splitting.StrictEnumeration.omega_iff,
      ``Splitting.StrictEnumeration.repeated_minimum,
      ``Splitting.StrictEnumeration.least,
      ``Splitting.split_of_priorities,
      ``Splitting.Events.settles,
      ``Splitting.Transfinite.certified_with,
      ``Splitting.Transfinite.certified_run,
      ``Splitting.Friedman.intermediate_of_schedule,
      ``Splitting.Friedman.exists_nonstrict_matrix,
      ``Splitting.Friedman.Matrix.to_supports,
      ``Splitting.Numerical.enumeration,
      ``Splitting.Numerical.exists_oracle,
      ``Splitting.Numerical.code_nat,
      ``Splitting.diagonal_realizes_splitting_of_priorities,
      ``Splitting.splitting_of_priorities,
      ``Splitting.Priority.Run.positive_diagonal_iff,
      ``Splitting.Priority.Run.answers,
      ``Splitting.Priority.Run.bound,
      ``Splitting.partial_bound,
      ``Splitting.Priority.windows_exist,
      ``Splitting.general_window_bounds,
      ``Splitting.PartialBound.trace_threshold,
      ``Splitting.Numerical.strong_iff,
      ``Splitting.Numerical.weak_iff,
      ``Splitting.Numerical.half_jump,
      ``Splitting.Numerical.top_jump,
      ``Splitting.Numerical.finite_query,
      ``Splitting.Friedman.changing_representatives,
      ``Splitting.Numerical.Routing.split,
      ``Splitting.Numerical.degree_range,
      ``Splitting.numerical_representatives,
      ``Splitting.Numerical.realized_jump,
      ``Splitting.Numerical.Inversion.invert,
      ``Splitting.Friedman.Matrix.translations,
      ``Splitting.Friedman.Matrix.realize,
      ``Splitting.Friedman.exclusion,
      ``Splitting.Friedman.intermediate,
      ``Splitting.Friedman.diagonal_realizes_splitting,
      ``Splitting.Friedman.Levels.above_least_without_incomparable,
      ``Splitting.Numerical.above_half,
      ``Splitting.Friedman.three_partitions,
      ``Splitting.Friedman.intermediate_with_three_partitions,
      ``Splitting.Friedman.three_partitions_with_dichotomy,
      ``Splitting.Friedman.Levels.level_division,
      ``Splitting.Friedman.Levels.level_split,
      ``Splitting.Friedman.Levels.below_irreducible,
      ``Splitting.RegularMatch.realize,
      ``Splitting.low_priority_split,
      ``Splitting.split_of_theta_le_kappa,
      ``Splitting.diagonal_realizes_splitting_of_theta_le_kappa,
      ``Splitting.splitting_of_theta_le_kappa,
      ``Splitting.Prediction.prediction_exists,
      ``Splitting.Prediction.prediction_lists,
      ``Splitting.Report.labels,
      ``Splitting.high_display,
      ``Splitting.Report.delay,
      ``Splitting.Report.split,
      ``Splitting.Report.edge_labels,
      ``Splitting.Report.successor_labels,
      ``Splitting.high_split,
      ``Splitting.split_above_of_projectum_le_cofinality,
      ``Splitting.LowLong.machine,
      ``Splitting.LowLong.Run.accurate,
      ``Splitting.LowLong.Run.correct,
      ``Splitting.LowLong.Run.exists_joint_test,
      ``Splitting.low_long_split,
      ``Splitting.low_split,
      ``Splitting.split_above_half_jump,
      ``Splitting.diagonal_realizes_splitting_above_half_jump,
      ``Splitting.complete_degree_splits,
      ``Splitting.diagonal_realizes_splitting_iff,
      ``Splitting.Numerical.Oracle.indices_tuple_iff,
      ``Splitting.Numerical.Oracle.numbers_tuple_iff,
      ``Splitting.support_enumeration,
      ``Splitting.short_support_of_collection,
      ``Splitting.Friedman.Levels.SingleLevel.matrix_lists,
      ``Splitting.Friedman.Levels.SingleLevel.row_code_bound,
      ``Splitting.possible_iff_coloring,
      ``Splitting.forced_iff_coloring,
      ``Splitting.PartialBound.ordinalProduct_trace,
      ``Splitting.Transfinite.partial_run,
      ``Splitting.SmallOrder.recursion,
      ``Splitting.SmallOrder.enumerate,
      ``Splitting.ShortSupport.graph,
      ``Splitting.ShortSupport.image,
      ``Splitting.shortGraph_native,
      ``Splitting.shortImage_native,
      ``Splitting.short_positive,
      ``recCof_isLeast, ``OrderType.length_eq_orderType,
      ``exists_strongly_incomparable, ``exists_full_support_disagreement,
      ``exists_pair_for_universal_relation, ``exists_pair_for_all_evaluators,
      ``weak_incomparable_high, ``regularity_and_weak_incomparability,
      ``weak_incomparable_regular, ``packed_regular_iff,
      ``AlephOmega.isAlephL, ``AlephOmega.disagreement_at_height,
      ``exists_level_with_full_support_disagreement,
      ``AlephOmegaOne.weak_comparison_and_cofinalities,
      ``AlephOmegaOne.weak_comparison_at_aleph, ``AlephOmegaOne.isAlephL,
      ``AlephOmegaOne.disagreement_at_height, ``AlephOmegaOne.separation] do
    unless (← getConstInfo decl).isTheorem do
      throwError "Expected a theorem at {decl}"

#print axioms Splitting.join_le_iff
#print axioms Splitting.le_join_iff
#print axioms Splitting.diagonal_complete
#print axioms Splitting.diagonal_nonrecursive
#print axioms Splitting.exists_half_jump
#print axioms Splitting.strong_join_iff_positive
#print axioms Splitting.collection_iff
#print axioms Splitting.regular_partition
#print axioms Splitting.regular_representative
#print axioms Splitting.diagonal_finite_cover
#print axioms Splitting.finite_cover_of_many_one_complete
#print axioms Splitting.diagonal_nonregular
#print axioms Splitting.exists_nonregular_complete_set
#print axioms Splitting.necessary_of_diagonal_realizes_splitting
#print axioms Splitting.exists_partition_realizing_splitting_iff
#print axioms Splitting.realization_iff
#print axioms Splitting.deletion_iff
#print axioms Splitting.exists_unbounded_zero_region
#print axioms Splitting.nontrivial_splitting_iff_exists_representative
#print axioms Splitting.exists_partition_realizing_splitting
#print axioms Splitting.regular_avoidance
#print axioms Splitting.regular_realizes_splitting_iff
#print axioms Splitting.full_projectum_realizes_splitting_iff
#print axioms Splitting.degree_splitting_iff
#print axioms Splitting.complete_degree_splits_of_collection
#print axioms Splitting.diagonal_splitting_of_collection
#print axioms Splitting.split_of_joint_test
#print axioms Splitting.prescribe_on_diagonal
#print axioms Splitting.diagonal_tame_partition
#print axioms Splitting.exists_tame_partition
#print axioms Splitting.modify_diagonal
#print axioms Splitting.partition_below_weak_oracle
#print axioms Splitting.realize_splitting_on_diagonal
#print axioms Splitting.diagonal_partitions_above_half_jump
#print axioms Splitting.omit_tail
#print axioms Splitting.split_of_projectum_rows
#print axioms Splitting.split_of_cofinality_rows
#print axioms Splitting.union_family_equivalent
#print axioms Splitting.offers_iff
#print axioms Splitting.Partition.families
#print axioms Splitting.Friedman.projectum_eq
#print axioms Splitting.Friedman.sigmaOneCof_eq
#print axioms Splitting.Friedman.kappa_eq
#print axioms Splitting.Friedman.theta_eq
#print axioms Splitting.Friedman.projectumCof_eq
#print axioms Splitting.modify
#print axioms Splitting.modify_partition
#print axioms Splitting.partition_families_iff
#print axioms Splitting.family_represented
#print axioms Splitting.exists_partition_realizing_splitting_iff_families
#print axioms Splitting.partition_degrees_iff_positive
#print axioms Splitting.prescribed_by_families_iff
#print axioms Splitting.Represents.union
#print axioms Splitting.diagonal_partition_below_half_jump
#print axioms Splitting.Friedman.regular_zero
#print axioms Splitting.Friedman.decoder
#print axioms Splitting.Friedman.pressing
#print axioms Splitting.low_partition_iff
#print axioms Splitting.exists_partition_realizing_splitting_iff_low_cover
#print axioms Splitting.high_select
#print axioms Splitting.OmegaRun.certified_run
#print axioms Splitting.OmegaRun.enumeration
#print axioms Splitting.projectum_omega_split
#print axioms Splitting.diagonal_realizes_splitting_of_projectum_omega
#print axioms Splitting.complete_degree_splits_of_projectum_omega
#print axioms Splitting.diagonal_realizes_splitting_iff_of_projectum_omega
#print axioms Splitting.Friedman.least_nonzero
#print axioms Splitting.Friedman.refine_split
#print axioms Splitting.Friedman.bound_function
#print axioms Splitting.strict_select
#print axioms Splitting.Priority.projectum_delay
#print axioms Splitting.split_of_omega_listing
#print axioms Splitting.StrictEnumeration.omega_iff
#print axioms Splitting.StrictEnumeration.repeated_minimum
#print axioms Splitting.StrictEnumeration.least
#print axioms Splitting.split_of_priorities
#print axioms Splitting.Events.settles
#print axioms Splitting.Transfinite.certified_with
#print axioms Splitting.Transfinite.certified_run
#print axioms Splitting.Friedman.intermediate_of_schedule
#print axioms Splitting.Friedman.exists_nonstrict_matrix
#print axioms Splitting.Friedman.Matrix.to_supports
#print axioms Splitting.Numerical.enumeration
#print axioms Splitting.Numerical.exists_oracle
#print axioms Splitting.Numerical.code_nat
#print axioms Splitting.diagonal_realizes_splitting_of_priorities
#print axioms Splitting.splitting_of_priorities
#print axioms Splitting.Priority.Run.positive_diagonal_iff
#print axioms Splitting.Priority.Run.answers
#print axioms Splitting.Priority.Run.bound
#print axioms Splitting.partial_bound
#print axioms Splitting.Priority.windows_exist
#print axioms Splitting.general_window_bounds
#print axioms Splitting.PartialBound.trace_threshold
#print axioms Splitting.Numerical.strong_iff
#print axioms Splitting.Numerical.weak_iff
#print axioms Splitting.Numerical.half_jump
#print axioms Splitting.Numerical.top_jump
#print axioms Splitting.Numerical.finite_query
#print axioms Splitting.Friedman.changing_representatives
#print axioms Splitting.Numerical.Routing.split
#print axioms Splitting.Numerical.degree_range
#print axioms Splitting.numerical_representatives
#print axioms Splitting.Numerical.realized_jump
#print axioms Splitting.Numerical.Inversion.invert
#print axioms Splitting.Friedman.Matrix.translations
#print axioms Splitting.Friedman.Matrix.realize
#print axioms Splitting.Friedman.exclusion
#print axioms Splitting.Friedman.intermediate
#print axioms Splitting.Friedman.diagonal_realizes_splitting
#print axioms Splitting.Friedman.Levels.above_least_without_incomparable
#print axioms Splitting.Numerical.above_half
#print axioms Splitting.Friedman.three_partitions
#print axioms Splitting.Friedman.intermediate_with_three_partitions
#print axioms Splitting.Friedman.three_partitions_with_dichotomy
#print axioms Splitting.Friedman.Levels.level_division
#print axioms Splitting.Friedman.Levels.level_split
#print axioms Splitting.Friedman.Levels.below_irreducible
#print axioms Splitting.RegularMatch.realize
#print axioms Splitting.low_priority_split
#print axioms Splitting.split_of_theta_le_kappa
#print axioms Splitting.diagonal_realizes_splitting_of_theta_le_kappa
#print axioms Splitting.splitting_of_theta_le_kappa
#print axioms Splitting.Prediction.prediction_exists
#print axioms Splitting.Prediction.prediction_lists
#print axioms Splitting.Report.labels
#print axioms Splitting.high_display
#print axioms Splitting.Report.delay
#print axioms Splitting.Report.split
#print axioms Splitting.Report.edge_labels
#print axioms Splitting.Report.successor_labels
#print axioms Splitting.high_split
#print axioms Splitting.split_above_of_projectum_le_cofinality
#print axioms Splitting.LowLong.machine
#print axioms Splitting.LowLong.Run.accurate
#print axioms Splitting.LowLong.Run.correct
#print axioms Splitting.LowLong.Run.exists_joint_test
#print axioms Splitting.low_long_split
#print axioms Splitting.low_split
#print axioms Splitting.split_above_half_jump
#print axioms Splitting.diagonal_realizes_splitting_above_half_jump
#print axioms Splitting.complete_degree_splits
#print axioms Splitting.diagonal_realizes_splitting_iff
#print axioms Splitting.Numerical.Oracle.indices_tuple_iff
#print axioms Splitting.Numerical.Oracle.numbers_tuple_iff
#print axioms Splitting.support_enumeration
#print axioms Splitting.short_support_of_collection
#print axioms Splitting.Friedman.Levels.SingleLevel.matrix_lists
#print axioms Splitting.Friedman.Levels.SingleLevel.row_code_bound
#print axioms Splitting.possible_iff_coloring
#print axioms Splitting.forced_iff_coloring
#print axioms Splitting.PartialBound.ordinalProduct_trace
#print axioms Splitting.Transfinite.partial_run
#print axioms Splitting.SmallOrder.recursion
#print axioms Splitting.SmallOrder.enumerate
#print axioms Splitting.ShortSupport.graph
#print axioms Splitting.ShortSupport.image
#print axioms Splitting.shortGraph_native
#print axioms Splitting.shortImage_native
#print axioms Splitting.short_positive
#print axioms recCof_isLeast
#print axioms OrderType.length_eq_orderType
#print axioms exists_strongly_incomparable
#print axioms exists_full_support_disagreement
#print axioms exists_pair_for_all_evaluators
#print axioms exists_level_with_full_support_disagreement
#print axioms strong_iff_separate
#print axioms Strong.weak
#print axioms signed_iff_weak
#print axioms codedTable_spec
#print axioms weak_incomparable_high
#print axioms recRegular_iff
#print axioms regularity_and_weak_incomparability
#print axioms packed_regular_iff
#print axioms AlephOmega.minima
#print axioms AlephOmegaOne.minima
#print axioms AlephOmega.isAlephL
#print axioms AlephOmegaOne.isAlephL
#print axioms AlephOmega.disagreement_at_height
#print axioms AlephOmegaOne.compare
#print axioms AlephOmegaOne.weak_comparison_at_aleph
#print axioms AlephOmegaOne.separation

open Order Ordinal
universe u

example (β : Ordinal.{u}) (h : IsSuccLimit β) :
    IsLeast {δ | δ ≤ β ∧ ∃ f, NativeMap β δ (projectum β) f ∧
      ∀ j < projectum β, ∃ i < δ, j ≤ f i} (projectumCof β) :=
  recCof_isLeast h (projectum_le h)

example (β : Ordinal.{u}) (h : IsSuccLimit β) :
    ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      ∀ i, ¬ ∃ T, Native4 Mem T ∧ ∀ P N : Obj β,
        ((∀ x, Mem x P → A i x) ∧ (∀ x, Mem x N → ¬ A i x)) ↔
        ∃ U V : Obj β, T P N U V ∧
          (∀ x, Mem x U → A (!i) x) ∧ (∀ x, Mem x V → ¬ A (!i) x) :=
  strong_incomparability β h

open Eval in
example (β : Ordinal.{u}) (h : IsSuccLimit β)
    (hc : sigmaOneCof β < projectum β) (hd : projectumCof β < projectum β) :
    ∃ A : Bool → Obj β → Prop,
      (∀ i, Native1 Mem (A i) ∧ (∀ x, A i x → x.val ∈ (projectum β).toZFSet) ∧
        A i (zeroObj h) ∧ ¬ A i (oneObj h)) ∧
      ∀ (i : Bool) (e : Obj β), ∃ P : Obj β,
        (∃ f : Set.Iio (projectum β) → Set.Iio (projectum β), StrictMono f ∧
          ∀ x : ZFSet.{u}, x ∈ P.val ↔ ∃ ξ, x = (f ξ).val.toZFSet) ∧
        ¬ ((∀ x, Mem x P → A i x) ↔
          ∃ U V : Obj β, SectionOfCode h e (pair P (pair (ops h).empty (pair U V))) ∧
            (∀ x, Mem x U → A (!i) x) ∧ (∀ x, Mem x V → ¬ A (!i) x)) :=
  full_support_disagreement β h ⟨hc, hd⟩

example : ∃ α : Ordinal.{u}, IsAlephL ω α ∧ ∃ h : IsSuccLimit (α * ω),
    projectum (α * ω) = α ∧ sigmaOneCof (α * ω) = ω ∧ projectumCof (α * ω) = ω ∧
    sigmaOneCof (α * ω) < projectum (α * ω) ∧ projectumCof (α * ω) < projectum (α * ω) ∧
    DisagreementAt h (codedTable h) :=
  ⟨AlephOmega.alpha, AlephOmega.isAlephL, AlephOmega.limit, AlephOmega.projectum_eq,
    AlephOmega.sigmaOneCof_eq, AlephOmega.projectumCof_eq,
    AlephOmega.cof_below.1, AlephOmega.cof_below.2, AlephOmega.disagreement_at_height⟩

example (v : ∀ x : ZFSet.{u}, ∃ a : Ordinal.{u}, x ∈ J a) :
    let α := (Cardinal.aleph (ω₁ : Ordinal.{u})).ord
    let β := α * ω
    IsAlephL ω₁ α ∧ ∃ h : IsSuccLimit β,
      (∀ X Y : Obj β → Prop, Weak Mem X Y ∨ Weak Mem Y X) ∧
      projectum β = α ∧ sigmaOneCof β = ω ∧ projectumCof β = ω₁ ∧
      sigmaOneCof β < projectum β ∧ projectumCof β < projectum β ∧
      DisagreementAt h (codedTable h) := by
  have w := AlephOmegaOne.constructible_iff.mpr v
  obtain ⟨hc, hd⟩ := (AlephOmegaOne.weak_comparison_and_cofinalities w).2
  exact ⟨AlephOmegaOne.isAlephL w, AlephOmegaOne.limit, AlephOmegaOne.compare w,
    AlephOmegaOne.projectum_eq, AlephOmegaOne.sigmaOneCof_eq,
    AlephOmegaOne.projectumCof_eq w, hc, hd, AlephOmegaOne.disagreement_at_height w⟩

example (β : Ordinal.{u}) (h : IsSuccLimit β) :
    (projectumCof β = projectum β ↔
      ∀ γ < projectum β, ∀ f, NativeMap β γ (projectum β) f →
        Native2 (@Mem β) (fun x y => ¬ Graph γ f x y) →
          ∃ j < projectum β, ∀ i < γ, f i < j) ∧
    (projectumCof β = projectum β → ∃ X Y : Obj β → Prop, Native1 Mem X ∧ Native1 Mem Y ∧
      (∀ x, X x → x.val ∈ (projectum β).toZFSet) ∧
      (∀ y, Y y → y.val ∈ (projectum β).toZFSet) ∧
      ¬ Weak Mem X Y ∧ ¬ Weak Mem Y X) := by
  obtain ⟨eq, r⟩ := regularity_and_weak_incomparability h
  refine ⟨eq, fun hd => ?_⟩
  obtain ⟨A, n, s, k⟩ := r hd
  exact ⟨A false, A true, n false, n true, s false, s true, k false, k true⟩

example (β : Ordinal.{u}) (h : IsSuccLimit β)
    (hc : sigmaOneCof β < projectum β) (hd : projectumCof β < projectum β) :
    ∃ A : Bool → Obj β → Prop,
      (∀ i, Native1 Mem (A i) ∧ (∀ x, A i x → x.val ∈ (projectum β).toZFSet) ∧
        A i (zeroObj h) ∧ ¬ A i (oneObj h)) ∧
      ∀ (i : Bool) (T : Obj β → Obj β → Obj β → Obj β → Prop), Native4 Mem T →
        ∃ P : Obj β, P.val ⊆ (projectum β).toZFSet ∧
          typeLT {ξ : Ordinal.{u} // ξ.toZFSet ∈ P.val} = Ordinal.lift.{u + 1} (projectum β) ∧
          ¬ ((∀ x, Mem x P → A i x) ↔
            ∃ U V : Obj β, T P (ops h).empty U V ∧
              (∀ x, Mem x U → A (!i) x) ∧ (∀ x, Mem x V → ¬ A (!i) x)) := by
  obtain ⟨A, norm, bad⟩ := exists_full_support_disagreement β h hc hd
  refine ⟨A, norm, ?_⟩
  intro i T ht
  obtain ⟨P, sub, len, fail⟩ := bad i T ht
  refine ⟨P, sub, ?_, fail⟩
  rw [OrderType.length_eq_orderType h ⟨hc, hd⟩ P sub, len]

section
open Splitting

variable {β : Ordinal.{u}} (h : IsSuccLimit β)
  (A : Obj β → Prop) (n : Native1 Mem A)

include h n in
example (c : sigmaOneCof β = β) :
    (∃ X : Bool → Obj β → Prop, (∀ i, Native1 Mem (X i)) ∧
      (∀ i, Strong Mem (X i) A ∧ ¬ Strong Mem A (X i)) ∧
      Strong Mem A (join h (X false) (X true)) ∧ Strong Mem (join h (X false) (X true)) A) ↔
    ¬ Strong Mem A (fun _ => False) :=
  degree_splitting_iff h c n

include h n in
example (c : sigmaOneCof β = β) (r : ∀ P : Obj β, Internal (fun x => Mem x P ∧ A x)) :
    (∃ X, RealizesNontrivialSplitting h A X) ↔ ¬ Native1 Mem (fun x => ¬ A x) :=
  regular_realizes_splitting_iff h c n r

example (c : sigmaOneCof β = β) :
    ((∃ X, RealizesNontrivialSplitting h (diagonal h) X) ↔ projectum β = β) ∧
    ∃ B X, Native1 Mem B ∧ SameDegree (diagonal h) B ∧ RealizesNontrivialSplitting h B X :=
  diagonal_splitting_of_collection h c

example (c : sigmaOneCof β = β) (b : projectum β < β) :
    ∃ B : Obj β → Prop, Native1 Mem B ∧ (∀ x, B x → Cut (projectum β) x) ∧
      ¬ RegularSet B ∧ SameDegree B (diagonal h) ∧
      ∀ (X Y : Obj β → Prop), (∀ x, B x ↔ X x ∨ Y x) →
        Strong Mem B X ∨ Strong Mem B Y := by
  obtain ⟨B, nb, sub, nr, eq, cover⟩ := exists_nonregular_complete_set h c b
  refine ⟨B, nb, sub, nr, eq, ?_⟩
  intro X Y e
  let Z : Fin 2 → Obj β → Prop := ![X, Y]
  have r := cover Z (fun x => by rw [Fin.exists_fin_two]; exact e x)
  rw [Fin.exists_fin_two] at r
  exact r

example (D : Obj β → Prop) (wk : Weak Mem (diagonal h) D)
    (Y : Bool → Obj β → Prop) (a : ∀ i, Native1 Mem (Y i)) (b : ∀ i, Strong Mem D (Y i)) :
    ∃ X, Partition (diagonal h) X ∧ (∀ i, SameDegree (X i) (Y i)) ∧
      (Strong Mem (diagonal h) (join h (X false) (X true)) ↔
        SameDegree (diagonal h) (join h (Y false) (Y true))) :=
  prescribe_on_diagonal h wk a b

include h n in
example {W : Obj β} (s : Splitting.Small W) (w : positive A W) :
    (∃ X, RealizesNontrivialSplitting h A X) ↔ ∃ O, NontrivialSplittingCondition A W O :=
  exists_partition_realizing_splitting_iff h n s w

include h n in
example {W : Obj β} (s : Splitting.Small W) (w : positive A W) (B : Bool → Obj β → Prop) :
    (∃ X, Partition A X ∧ ∀ i, SameDegree (X i) (B i)) ↔
      ∃ O, RealizationCondition A W B O :=
  realization_iff h n s w B

include h n in
example (hp : projectum β = β) :
    (∃ X, RealizesNontrivialSplitting h A X) ↔ ¬ Native1 Mem (fun x => ¬ A x) :=
  full_projectum_realizes_splitting_iff h hp n

example (p : projectum β = ω) :
    ∃ X, NontrivialDegreeSplitting h (diagonal h) X :=
  complete_degree_splits_of_projectum_omega h p

example (p : projectum β = ω) (c : sigmaOneCof β < β) :
    ∃ D X, Native1 Mem D ∧ Native1 Mem (fun x => ¬ D x) ∧ Weak Mem (diagonal h) D ∧
      RealizesNontrivialSplitting h (diagonal h) X ∧ ∀ i, StrictlyBelow D (X i) :=
  diagonal_realizes_splitting_of_projectum_omega h p c

end

section
open Splitting Splitting.Friedman

example (β : Ordinal.{u}) (h : IsSuccLimit β) (p : theta β ≤ kappa β)
    (q : kappa β ≤ sigmaOneCof β) (c : sigmaOneCof β < β) :
    ∃ D X, Native1 Mem D ∧ Native1 Mem (fun x => ¬ D x) ∧ Weak Mem (diagonal h) D ∧
      RealizesNontrivialSplitting h (diagonal h) X ∧ ∀ i, StrictlyBelow D (X i) :=
  diagonal_realizes_splitting_of_priorities h p q c

example (β : Ordinal.{u}) (h : IsSuccLimit β) (p : projectum β = ω)
    (c : sigmaOneCof β = ω) (b : ω < β) :
    ∃ D, Native1 Mem D ∧ Native1 Mem (fun x => ¬ D x) ∧ Weak Mem (diagonal h) D ∧
      StrictlyBelow (fun _ => False) D ∧ StrictlyBelow D (diagonal h) ∧
      ∀ X, Native1 Mem X → Strong Mem D X →
        ∃ A, Native1 Mem (Numerical.Numbers h A) ∧ SameDegree (Numerical.Numbers h A) X :=
  numerical_representatives h p c b

example (β : Ordinal.{u}) (h : IsSuccLimit β)
    (pc : projectum β ≤ sigmaOneCof β) (hc : sigmaOneCof β < β)
    {A D : Obj β → Prop} {B : Bool → Obj β → Prop}
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) (a : Native1 Mem A) (top : StrictlyBelow D A)
    (b : ∀ i, Native1 Mem (B i)) (up : ∀ i, Strong Mem D (B i)) :
    (∃ X, Partition A X ∧ ∀ i, SameDegree (X i) (B i)) ↔
    ∃ V : Bool → Obj β → Obj β, (∀ i, IncreasingFamily (V i)) ∧
      SeparatedOn A (V false) (V true) ∧
      ∀ i, Equivalent (RestrictedPositive A (V i)) (positive (B i)) :=
  prescribed_by_families_iff h pc hc n m wk a top b up

example (β : Ordinal.{u}) (h : IsSuccLimit β) (p : projectum β = ω)
    (c : sigmaOneCof β = ω) (b : ω < β) (D X : Obj β → Prop)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (w : Weak Mem (diagonal h) D)
    (a : Native1 Mem X) (r : StrictlyBelow D X) :
    ∃ A : Bool → ℕ → Prop, NontrivialDegreeSplitting h X (fun i => Numerical.Numbers h (A i)) ∧
      ∀ i, StrictlyBelow D (Numerical.Numbers h (A i)) :=
  Numerical.above_half h p c b n m w a r

example :
    ∃ H : Obj (alephL.{u} (alephL 1) * ω) → Prop, ∃ X,
      Native1 Mem H ∧ Native1 Mem (fun x => ¬ H x) ∧ Weak Mem (diagonal limit) H ∧
      RealizesNontrivialSplitting limit (diagonal limit) X ∧ ∀ i, StrictlyBelow H (X i) :=
  Friedman.diagonal_realizes_splitting

example :
    ∃ H B : Obj (alephL.{u} (alephL 1) * ω) → Prop,
      Native1 Mem H ∧ Native1 Mem (fun x => ¬ H x) ∧ Weak Mem (diagonal limit) H ∧
      Native1 Mem B ∧ StrictlyBelow H B ∧ StrictlyBelow B (diagonal limit) ∧
      ∀ X : Bool → Obj height → Prop, (∀ i, Native1 Mem (X i)) →
        SameDegree B (join limit (X false) (X true)) → ∃ i, SameDegree B (X i) :=
  Friedman.intermediate

example :
    ∃ D X A : Obj (alephL.{u} (alephL 1) * ω) → Prop,
      Native1 Mem D ∧ Native1 Mem (fun x => ¬ D x) ∧ Weak Mem (diagonal limit) D ∧
      Native1 Mem X ∧ Native1 Mem A ∧
      StrictlyBelow D A ∧ StrictlyBelow A X ∧ StrictlyBelow X (diagonal limit) ∧
      (∀ Y : Bool → Obj height → Prop, (∀ i, Native1 Mem (Y i)) →
        SameDegree X (join limit (Y false) (Y true)) → ∃ i, SameDegree X (Y i)) ∧
      (∀ Z, Partition A Z → ∀ i, Strong Mem (Z i) D ∨ SameDegree (Z i) A) ∧
      (∀ Z, Partition A Z → Strong Mem (Z false) (Z true) ∨ Strong Mem (Z true) (Z false)) ∧
      (∃ B, Native1 Mem B ∧ SameDegree A B ∧
        (∃ Z, IncomparablePartitionWithSmallerJoin limit B Z ∧ ∀ i, StrictlyBelow D (Z i)) ∧
        ¬ ∃ Z, RealizesNontrivialSplitting limit B Z) ∧
      (∃ C, Native1 Mem C ∧ SameDegree A C ∧
        ∃ Z, RealizesNontrivialSplitting limit C Z ∧ ∀ i, StrictlyBelow D (Z i)) :=
  Friedman.three_partitions_with_dichotomy

end

section
open Splitting

variable {β : Ordinal.{u}} (h : IsSuccLimit β)

example :
    ∃ X : Bool → Obj β → Prop, (∀ i, Native1 Mem (X i)) ∧
      (∀ i, Strong Mem (X i) (diagonal h) ∧ ¬ Strong Mem (diagonal h) (X i)) ∧
      Strong Mem (diagonal h) (join h (X false) (X true)) ∧
      Strong Mem (join h (X false) (X true)) (diagonal h) :=
  complete_degree_splits h

example (hc : sigmaOneCof β < β) :
    ∃ D X, Native1 Mem D ∧ Native1 Mem (fun x => ¬ D x) ∧ Weak Mem (diagonal h) D ∧
      RealizesNontrivialSplitting h (diagonal h) X ∧ ∀ i, StrictlyBelow D (X i) :=
  diagonal_realizes_splitting_above_half_jump h hc

example :
    (∃ X, RealizesNontrivialSplitting h (diagonal h) X) ↔ sigmaOneCof β < β ∨ projectum β = β :=
  diagonal_realizes_splitting_iff h

end
