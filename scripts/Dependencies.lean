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
