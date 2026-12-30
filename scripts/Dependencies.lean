import Friedberg_Muchnik_Ordinal_Recursion
import Lean.Elab.Command
import Lean.Util.FoldConsts

open Lean Elab Command OrdinalRecursion in
run_cmd do
  let env ← getEnv
  let kernel := env.toKernelEnv
  let usesDisagreement := #[
    ``exists_strongly_incomparable, ``exists_full_support_disagreement,
    ``strong_incomparability, ``full_support_disagreement,
    ``exists_pair_for_all_evaluators, ``exists_level_with_full_support_disagreement,
    ``AlephOmega.disagreement_at_height,
    ``AlephOmegaOne.disagreement_at_height, ``AlephOmegaOne.separation]
  for root in usesDisagreement ++ #[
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
      ``weak_incomparable_high, ``regularity_and_weak_incomparability, ``packed_regular_iff,
      ``AlephOmega.minima, ``AlephOmegaOne.minima,
      ``AlephOmega.isAlephL, ``AlephOmegaOne.isAlephL, ``AlephOmegaOne.projectumCof_eq,
      ``AlephOmegaOne.weak_comparison_and_cofinalities, ``AlephOmegaOne.weak_comparison_at_aleph] do
    let mut seen : NameSet := {}
    let mut todo : List Name := [root]
    let mut axioms : NameSet := {}
    let mut sources : NameSet := {}
    let mut localCount : Nat := 0
    while !todo.isEmpty do
      let name := todo.head!
      todo := todo.tail!
      if seen.contains name then continue
      seen := seen.insert name
      let some ci := kernel.find? name | throwError "Missing dependency {name} in {root}"
      if ci.isUnsafe || ci.isPartial then
        throwError "Unsafe or partial dependency {name} in {root}"
      if let .axiomInfo _ := ci then
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains name do
          throwError "Unexpected axiom {name} in {root}"
        axioms := axioms.insert name
      if let some idx := env.getModuleIdxFor? name then
        let origin := env.header.moduleNames[idx.toNat]!
        if (`Friedberg_Muchnik_Ordinal_Recursion).isPrefixOf origin then
          sources := sources.insert origin
          localCount := localCount + 1
      todo := ci.getUsedConstantsAsSet.toList ++ todo
    if root == ``Splitting.complete_degree_splits || root == ``Splitting.diagonal_realizes_splitting_iff then
      for part in #[``Splitting.complete_degree_splits_of_collection,
          ``Splitting.low_priority_split, ``Splitting.low_long_split,
          ``Splitting.split_above_of_projectum_le_cofinality, ``Splitting.Report.split] do
        unless seen.contains part do throwError "Missing splitting case {part} in {root}"
    if (`OrdinalRecursion.Splitting).isPrefixOf root then
      if seen.contains ``AlephOmegaOne.Constructible then
        throwError "Unexpected use of V = L in {root}"
    if usesDisagreement.contains root then
      unless seen.contains ``Short.solution && seen.contains ``Long.solution do
        throwError "The two constructions are not both reachable from {root}"
    if root == ``exists_level_with_full_support_disagreement then
      unless seen.contains ``AlephOmega.cof_below &&
          seen.contains ``AlephOmega.disagreement_at_height do
        throwError "Missing unconditional instance of full support disagreement"
      if seen.contains ``AlephOmegaOne.Constructible then
        throwError "Unexpected use of V = L"
    if root == ``AlephOmegaOne.weak_comparison_and_cofinalities ||
        root == ``AlephOmegaOne.weak_comparison_at_aleph then
      unless seen.contains ``AlephOmegaOne.compare do
        throwError "Missing direct weak comparison"
    if root == ``weak_incomparable_high || root == ``strong_incomparability then
      unless seen.contains ``no_negative_tests_high && seen.contains ``HighOrdinal.no_correct do
        throwError "Missing high-cofinality construction in {root}"
    if root == ``regularity_and_weak_incomparability then
      for part in #[``recRegular_iff, ``Regular.Setting.output_cut, ``no_negative_tests_equal,
          ``no_negative_tests_above] do
        unless seen.contains part do throwError "Missing case or regularity proof: {part}"
    if root == ``strong_incomparability || root == ``exists_strongly_incomparable then
      for part in #[``incomparable_high, ``incomparable_regular, ``no_negative_tests_regular,
          ``full_support_disagreement] do
        unless seen.contains part do throwError "Missing case {part} in {root}"
    logInfo m!"{root} uses {localCount} local declarations from {sources.toList.length} modules."
    logInfo m!"Axioms {axioms.toList}"
