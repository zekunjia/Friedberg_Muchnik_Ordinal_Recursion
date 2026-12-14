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
