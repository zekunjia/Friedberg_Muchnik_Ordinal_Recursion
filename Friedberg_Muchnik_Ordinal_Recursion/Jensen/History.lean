module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Stages

namespace OrdinalRecursion

@[expose] public section

universe u

open Ordinal Order ZFSet

variable {α β ν τ : Ordinal.{u}} {x h i : ZFSet.{u}}

theorem mem_C_iff : x ∈ C ν ↔ ∃ ξ < ν, x ∈ CPlus (C ξ) := by
  constructor
  · induction ν using Ordinal.limitRecOn with
    | zero => simp
    | add_one ξ _ =>
      rw [C_succ]
      exact fun hx => ⟨ξ, lt_succ ξ, hx⟩
    | limit ν hl ih =>
      rw [C_limit hl, mem_iUnion]
      rintro ⟨j, hx⟩
      obtain ⟨ξ, hξ, hx⟩ := ih j j.property hx
      exact ⟨ξ, hξ.trans j.property, hx⟩
  · rintro ⟨ξ, hξ, hx⟩
    rw [← C_succ] at hx
    exact C_mono (succ_le_iff.mpr hξ) hx

theorem Auxiliary.binary_comp {n : ℕ} (e : RudExpr 2) (a b : RudExpr n)
    (v : Fin n → ZFSet.{u}) :
    (RudExpr.comp e ![a, b]).eval v = e.eval ![a.eval v, b.eval v] := by
  rw [RudExpr.eval]
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl

namespace StageCheck

noncomputable def rowCode : RudExpr 2 :=
  .overPairs (.var 0) (.ifMem (.var 1) (.var 3)
    (.comp CPlusCode.{u} (fun _ => .var 0)))

noncomputable def row (h i : ZFSet.{u}) : ZFSet.{u} := rowCode.{u}.eval ![h, i]

theorem mem_row : x ∈ row h i ↔
    ∃ j y, ZFSet.pair j y ∈ h ∧ j ∈ i ∧ x ∈ CPlus y := by
  simp only [row, rowCode, RudExpr.mem_overPairs, RudExpr.mem_ifMem]
  have he (y : ZFSet.{u}) : (fun _ : Fin 1 => y) = ![y] := by
    funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    rfl
  apply exists_congr
  intro j
  apply exists_congr
  intro y
  change _ ∧ j ∈ i ∧ x ∈ CPlusCode.{u}.eval (fun _ => y) ↔ _
  rw [he]
  rfl

noncomputable def replayCode : RudExpr 2 :=
  .bUnion (.var 1) (.sing (.orderedPair (.var 0)
    (.comp rowCode.{u} ![.var 1, .var 0])))

noncomputable def replay (h i : ZFSet.{u}) : ZFSet.{u} := replayCode.{u}.eval ![h, i]

theorem mem_replay :
    x ∈ replay h i ↔ ∃ j ∈ i, x = ZFSet.pair j (row h j) := by
  simp only [replay, replayCode, RudExpr.mem_eval_bUnion, RudExpr.eval_sing,
    mem_singleton, RudExpr.eval_orderedPair, Auxiliary.binary_comp]
  rfl

theorem pair_mem_replay {j y : ZFSet.{u}} :
    ZFSet.pair j y ∈ replay h i ↔ j ∈ i ∧ y = row h j := by
  simp [mem_replay, pair_inj]

theorem row_stageHistory (hν : ν ≤ τ) :
    row (stageHistory τ) ν.toZFSet = C ν := by
  ext z
  rw [mem_row, mem_C_iff]
  constructor
  · rintro ⟨j, y, hj, hjν, hz⟩
    obtain ⟨ξ, hξ, rfl⟩ := mem_toZFSet_iff.mp hjν
    obtain ⟨_, rfl⟩ := pair_mem_stageHistory.mp hj
    exact ⟨ξ, hξ, hz⟩
  · rintro ⟨ξ, hξ, hz⟩
    exact ⟨ξ.toZFSet, C ξ, pair_mem_stageHistory.mpr ⟨hξ.trans_le hν, rfl⟩,
      toZFSet_mem_toZFSet_iff.mpr hξ, hz⟩

theorem row_of_replay (he : h = replay h τ.toZFSet) (hν : ν < τ) :
    row h ν.toZFSet = C ν := by
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
    ext z
    rw [mem_row, mem_C_iff]
    constructor
    · rintro ⟨j, y, hj, hjν, hz⟩
      obtain ⟨ξ, hξ, rfl⟩ := mem_toZFSet_iff.mp hjν
      rw [he, pair_mem_replay] at hj
      rw [hj.2, ih ξ hξ (hξ.trans hν)] at hz
      exact ⟨ξ, hξ, hz⟩
    · rintro ⟨ξ, hξ, hz⟩
      refine ⟨ξ.toZFSet, C ξ, ?_, toZFSet_mem_toZFSet_iff.mpr hξ, hz⟩
      rw [he, pair_mem_replay]
      exact ⟨toZFSet_mem_toZFSet_iff.mpr (hξ.trans hν), (ih ξ hξ (hξ.trans hν)).symm⟩

theorem replay_iff : h = replay h τ.toZFSet ↔ h = stageHistory τ := by
  constructor
  · intro he
    ext z
    rw [he, mem_replay, mem_stageHistory]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨ν, hν, rfl⟩ := mem_toZFSet_iff.mp hj
      exact ⟨ν, hν, by rw [row_of_replay he hν]⟩
    · rintro ⟨ν, hν, rfl⟩
      exact ⟨ν.toZFSet, toZFSet_mem_toZFSet_iff.mpr hν, by rw [row_of_replay he hν]⟩
  · rintro rfl
    ext z
    rw [mem_stageHistory, mem_replay]
    constructor
    · rintro ⟨ν, hν, rfl⟩
      exact ⟨ν.toZFSet, toZFSet_mem_toZFSet_iff.mpr hν, by rw [row_stageHistory hν.le]⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨ν, hν, rfl⟩ := mem_toZFSet_iff.mp hj
      exact ⟨ν, hν, by rw [row_stageHistory hν.le]⟩

noncomputable def limitCode : RudExpr 1 :=
  .bUnion (.ordinals (.var 0)) (.bUnion (.var 1)
    (.ifEq (.var 0) (.comp replayCode.{u} ![.var 0, .var 1])
      (.sing (.orderedPair (.var 1) (.comp rowCode.{u} ![.var 0, .var 1])))))

theorem mem_limitCode {T : ZFSet.{u}} :
    x ∈ limitCode.{u}.run T ↔ ∃ i ∈ T.sep IsOrdinal, ∃ h ∈ T,
      h = replay h i ∧ x = ZFSet.pair i (row h i) := by
  simp only [RudExpr.run, limitCode, RudExpr.mem_eval_bUnion, RudExpr.eval_ordinals,
    RudExpr.mem_ifEq, RudExpr.eval_sing, mem_singleton, RudExpr.eval_orderedPair,
    Auxiliary.binary_comp]
  rfl

theorem run_limitCode (hτ : IsSuccLimit τ)
    (ih : ∀ ν < τ, stageHistory ν ∈ S τ) :
    limitCode.{u}.run (S τ) = stageHistory τ := by
  ext z
  rw [mem_limitCode, ordinals_S hτ, mem_stageHistory]
  constructor
  · rintro ⟨i, hi, h, _, he, rfl⟩
    obtain ⟨ν, hν, rfl⟩ := mem_toZFSet_iff.mp hi
    rw [replay_iff.mp he, row_stageHistory le_rfl]
    exact ⟨ν, hν, rfl⟩
  · rintro ⟨ν, hν, rfl⟩
    exact ⟨ν.toZFSet, toZFSet_mem_toZFSet_iff.mpr hν, _, ih ν hν,
      replay_iff.mpr rfl, by rw [row_stageHistory le_rfl]⟩

end StageCheck

theorem stageHistory_mem_S (hβ : IsSuccLimit β) (hτ : τ < β) :
    stageHistory τ ∈ S β := by
  induction τ using Ordinal.limitRecOn generalizing β with
  | zero => rw [stageHistory_zero]; exact empty_mem_S hβ
  | add_one τ ih =>
    have ht := (lt_succ τ).trans hτ
    rw [stageHistory_succ]
    exact (S_rudClosed β).insert
      (pair_mem_S ((toZFSet_mem_S hβ).mpr ht) ((C_mem_S hβ).mpr ht)) (ih hβ ht)
  | limit τ hl ih =>
    have hs : S τ ∈ S β := by
      rw [← C_eq_S hl]
      exact (C_mem_S hβ).mpr hτ
    rw [← StageCheck.run_limitCode hl (fun ν hν => ih ν hν hl hν)]
    exact RudExpr.run_mem (S_rudClosed β) hs

def Hist (h i : Obj β) : Prop :=
  i.val.IsOrdinal ∧ h.val = StageCheck.replay h.val i.val

def Stage (i y : Obj β) : Prop :=
  ∃ h : Obj β, Hist h i ∧ y.val = StageCheck.row h.val i.val

theorem hist_iff {i h : Obj β} (hβ : IsSuccLimit β) :
    Hist h i ↔ ∃ ν < β, i.val = ν.toZFSet ∧ h.val = stageHistory ν := by
  constructor
  · rintro ⟨hi, he⟩
    have hx := hi.toZFSet_rank_eq
    rw [← hx] at he
    exact ⟨i.val.rank, (rank_lt_of_mem i.property).trans_eq (rank_S hβ),
      hx.symm, StageCheck.replay_iff.mp he⟩
  · rintro ⟨ν, _, he, hh⟩
    unfold Hist
    rw [he]
    exact ⟨isOrdinal_toZFSet _, StageCheck.replay_iff.mpr hh⟩

theorem stage_iff {i y : Obj β} (hβ : IsSuccLimit β) :
    Stage i y ↔ ∃ ν < β, i.val = ν.toZFSet ∧ y.val = C ν := by
  constructor
  · rintro ⟨h, hh, hy⟩
    obtain ⟨ν, hν, hi, he⟩ := (hist_iff hβ).mp hh
    rw [hi, he, StageCheck.row_stageHistory le_rfl] at hy
    exact ⟨ν, hν, hi, hy⟩
  · rintro ⟨ν, hν, hi, hy⟩
    refine ⟨⟨_, stageHistory_mem_S hβ hν⟩, (hist_iff hβ).mpr ⟨ν, hν, hi, rfl⟩, ?_⟩
    rw [hi, hy]
    exact (StageCheck.row_stageHistory le_rfl).symm

section Definability

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {h i y : Γ → Obj β}

theorem Auxiliary.bounded_binary (e : RudExpr 2) (hh : Term v h) (hi : Term v i)
    (hy : Term v y) :
    Bounded Mem v (fun w => (y w).val = e.eval ![(h w).val, (i w).val]) := by
  have b : ∀ j : Fin 2, Term v (fun w => ![h w, i w] j) := by
    intro j
    cases j using Fin.cases with
    | zero => exact hh
    | succ j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact hi
  apply (e.bounded_graph (a := fun w => ![h w, i w]) b hy).congr
  intro w
  rw [← Subtype.val_inj]
  have he : (fun j => (![h w, i w] j).val) = ![(h w).val, (i w).val] := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
  rw [← he]
  rfl

theorem Bounded.hist (hh : Term v h) (hi : Term v i) :
    Bounded Mem v (fun w => Hist (h w) (i w)) :=
  (Bounded.ordinal hi).conj (Auxiliary.bounded_binary StageCheck.replayCode.{u} hh hi hh)

theorem Bounded.stage_row (hh : Term v h) (hi : Term v i) (hy : Term v y) :
    Bounded Mem v (fun w => (y w).val = StageCheck.row (h w).val (i w).val) :=
  Auxiliary.bounded_binary StageCheck.rowCode.{u} hh hi hy

theorem SigmaOne.stage (hi : Term v i) (hy : Term v y) :
    SigmaOne Mem v (fun w => Stage (i w) (y w)) :=
  .ex (.matrix ((Bounded.hist .last hi.lift).conj
    (Bounded.stage_row .last hi.lift hy.lift)))

end Definability

end

end OrdinalRecursion
