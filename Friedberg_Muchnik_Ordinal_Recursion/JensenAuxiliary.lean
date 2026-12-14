module

public import Friedberg_Muchnik_Ordinal_Recursion.JensenHistory

namespace OrdinalRecursion.Auxiliary

@[expose] public section

universe u

open Ordinal Order ZFSet

variable (d : RudExpr 1) {α β ν τ : Ordinal.{u}} {x h i : ZFSet.{u}}

noncomputable def value (ν : Ordinal.{u}) : ZFSet.{u} :=
  ⋃ i : Set.Iio ν, d.run (value i)
termination_by ν
decreasing_by exact i.property

theorem mem_value : x ∈ value d ν ↔ ∃ ξ < ν, x ∈ d.run (value d ξ) := by
  rw [value]
  simp

@[simp] theorem value_zero : value d (0 : Ordinal.{u}) = ∅ := by
  ext
  simp [mem_value]

theorem value_mono (h : α ≤ β) : value d α ⊆ value d β := by
  intro x hx
  obtain ⟨ξ, hξ, hx⟩ := (mem_value d).mp hx
  exact (mem_value d).mpr ⟨ξ, hξ.trans_le h, hx⟩

theorem value_succ (hd : ∀ x : ZFSet.{u}, x ⊆ d.run x) (ν : Ordinal.{u}) :
    value d (ν + 1) = d.run (value d ν) := by
  ext x
  rw [mem_value]
  constructor
  · rintro ⟨ξ, hξ, hx⟩
    rcases (lt_succ_iff.mp hξ).eq_or_lt with rfl | ht
    · exact hx
    · exact hd _ ((mem_value d).mpr ⟨ξ, ht, hx⟩)
  · exact fun hx => ⟨ν, lt_succ ν, hx⟩

theorem value_limit (h : IsSuccLimit ν) :
    value d ν = ⋃ i : Set.Iio ν, value d i := by
  ext x
  rw [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨ξ, hξ, hx⟩ := (mem_value d).mp hx
    exact ⟨⟨ξ + 1, h.succ_lt hξ⟩, (mem_value d).mpr ⟨ξ, lt_succ ξ, hx⟩⟩
  · rintro ⟨j, hj⟩
    exact value_mono d j.property.le hj

noncomputable def history (τ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range fun i : Set.Iio τ => ZFSet.pair i.val.toZFSet (value d i)

theorem mem_history : x ∈ history d τ ↔
    ∃ ν < τ, x = ZFSet.pair ν.toZFSet (value d ν) := by
  rw [history, mem_range]
  exact ⟨fun ⟨i, he⟩ => ⟨i.val, i.property, he.symm⟩,
    fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he.symm⟩⟩

theorem pair_mem_history :
    ZFSet.pair ν.toZFSet x ∈ history d τ ↔ ν < τ ∧ x = value d ν := by
  simp [mem_history, pair_inj, toZFSet_injective.eq_iff]

@[simp] theorem history_zero : history d (0 : Ordinal.{u}) = ∅ := by
  ext
  simp [mem_history]

theorem history_succ (τ : Ordinal.{u}) :
    history d (τ + 1) = insert (ZFSet.pair τ.toZFSet (value d τ)) (history d τ) := by
  ext x
  rw [mem_history, mem_insert_iff, mem_history]
  constructor
  · rintro ⟨ν, hν, rfl⟩
    rcases (lt_succ_iff.mp hν).eq_or_lt with rfl | h
    · exact .inl rfl
    · exact .inr ⟨ν, h, rfl⟩
  · rintro (rfl | ⟨ν, h, rfl⟩)
    · exact ⟨τ, lt_succ τ, rfl⟩
    · exact ⟨ν, h.trans (lt_succ τ), rfl⟩

noncomputable def rowCode : RudExpr 2 :=
  .overPairs (.var 0) (.ifMem (.var 1) (.var 3)
    (.comp d (fun _ => .var 0)))

noncomputable def row (h i : ZFSet.{u}) : ZFSet.{u} := (rowCode d).eval ![h, i]

theorem mem_row : x ∈ row d h i ↔
    ∃ j y, ZFSet.pair j y ∈ h ∧ j ∈ i ∧ x ∈ d.run y := by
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
  change _ ∧ j ∈ i ∧ x ∈ d.eval (fun _ => y) ↔ _
  rw [he]
  rfl

noncomputable def replayCode : RudExpr 2 :=
  .bUnion (.var 1) (.sing (.orderedPair (.var 0)
    (.comp (rowCode d) ![.var 1, .var 0])))

noncomputable def replay (h i : ZFSet.{u}) : ZFSet.{u} := (replayCode d).eval ![h, i]

theorem binary_comp {n : ℕ} (e : RudExpr 2) (a b : RudExpr n)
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

theorem mem_replay :
    x ∈ replay d h i ↔ ∃ j ∈ i, x = ZFSet.pair j (row d h j) := by
  simp only [replay, replayCode, RudExpr.mem_eval_bUnion, RudExpr.eval_sing,
    mem_singleton, RudExpr.eval_orderedPair, binary_comp]
  rfl

theorem pair_mem_replay {j y : ZFSet.{u}} :
    ZFSet.pair j y ∈ replay d h i ↔ j ∈ i ∧ y = row d h j := by
  simp [mem_replay, pair_inj]

theorem row_history (hν : ν ≤ τ) :
    row d (history d τ) ν.toZFSet = value d ν := by
  ext z
  rw [mem_row, mem_value]
  constructor
  · rintro ⟨j, y, hj, hjν, hz⟩
    obtain ⟨ξ, hξ, rfl⟩ := mem_toZFSet_iff.mp hjν
    obtain ⟨_, rfl⟩ := (pair_mem_history d).mp hj
    exact ⟨ξ, hξ, hz⟩
  · rintro ⟨ξ, hξ, hz⟩
    exact ⟨ξ.toZFSet, value d ξ, (pair_mem_history d).mpr ⟨hξ.trans_le hν, rfl⟩,
      toZFSet_mem_toZFSet_iff.mpr hξ, hz⟩

theorem row_of_replay (he : h = replay d h τ.toZFSet) (hν : ν < τ) :
    row d h ν.toZFSet = value d ν := by
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
    ext z
    rw [mem_row, mem_value]
    constructor
    · rintro ⟨j, y, hj, hjν, hz⟩
      obtain ⟨ξ, hξ, rfl⟩ := mem_toZFSet_iff.mp hjν
      rw [he, pair_mem_replay] at hj
      rw [hj.2, ih ξ hξ (hξ.trans hν)] at hz
      exact ⟨ξ, hξ, hz⟩
    · rintro ⟨ξ, hξ, hz⟩
      refine ⟨ξ.toZFSet, value d ξ, ?_, toZFSet_mem_toZFSet_iff.mpr hξ, hz⟩
      rw [he, pair_mem_replay]
      exact ⟨toZFSet_mem_toZFSet_iff.mpr (hξ.trans hν), (ih ξ hξ (hξ.trans hν)).symm⟩

theorem replay_iff : h = replay d h τ.toZFSet ↔ h = history d τ := by
  constructor
  · intro he
    ext z
    rw [he, mem_replay, mem_history]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨ν, hν, rfl⟩ := mem_toZFSet_iff.mp hj
      exact ⟨ν, hν, by rw [row_of_replay d he hν]⟩
    · rintro ⟨ν, hν, rfl⟩
      exact ⟨ν.toZFSet, toZFSet_mem_toZFSet_iff.mpr hν, by rw [row_of_replay d he hν]⟩
  · rintro rfl
    ext z
    rw [mem_history, mem_replay]
    constructor
    · rintro ⟨ν, hν, rfl⟩
      exact ⟨ν.toZFSet, toZFSet_mem_toZFSet_iff.mpr hν, by rw [row_history d hν.le]⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨ν, hν, rfl⟩ := mem_toZFSet_iff.mp hj
      exact ⟨ν, hν, by rw [row_history d hν.le]⟩

noncomputable def limitCode : RudExpr 1 :=
  .bUnion (.ordinals (.var 0)) (.bUnion (.var 1)
    (.ifEq (.var 0) (.comp (replayCode d) ![.var 0, .var 1])
      (.sing (.orderedPair (.var 1) (.comp (rowCode d) ![.var 0, .var 1])))))

theorem mem_limitCode {T : ZFSet.{u}} :
    x ∈ (limitCode d).run T ↔ ∃ i ∈ T.sep IsOrdinal, ∃ h ∈ T,
      h = replay d h i ∧ x = ZFSet.pair i (row d h i) := by
  simp only [RudExpr.run, limitCode, RudExpr.mem_eval_bUnion, RudExpr.eval_ordinals,
    RudExpr.mem_ifEq, RudExpr.eval_sing, mem_singleton, RudExpr.eval_orderedPair, binary_comp]
  rfl

theorem run_limitCode (hτ : IsSuccLimit τ)
    (ih : ∀ ν < τ, history d ν ∈ S τ) :
    (limitCode d).run (S τ) = history d τ := by
  ext z
  rw [mem_limitCode, ordinals_S hτ, mem_history]
  constructor
  · rintro ⟨i, hi, h, _, he, rfl⟩
    obtain ⟨ν, hν, rfl⟩ := mem_toZFSet_iff.mp hi
    rw [(replay_iff d).mp he, row_history d le_rfl]
    exact ⟨ν, hν, rfl⟩
  · rintro ⟨ν, hν, rfl⟩
    exact ⟨ν.toZFSet, toZFSet_mem_toZFSet_iff.mpr hν, _, ih ν hν,
      (replay_iff d).mpr rfl, by rw [row_history d le_rfl]⟩

theorem state_of_history (hβ : IsSuccLimit β) (hτ : τ < β)
    (hm : history d τ ∈ S β) : value d τ ∈ S β := by
  rw [← row_history d le_rfl]
  unfold row
  apply S_rudClosed
  intro j
  cases j using Fin.cases with
  | zero => exact hm
  | succ j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact (toZFSet_mem_S hβ).mpr hτ

theorem history_mem_S (hβ : IsSuccLimit β) (hτ : τ < β) :
    history d τ ∈ S β := by
  induction τ using Ordinal.limitRecOn generalizing β with
  | zero => rw [history_zero]; exact empty_mem_S hβ
  | add_one τ ih =>
    have ht := (lt_succ τ).trans hτ
    have hm := ih hβ ht
    rw [history_succ]
    exact (S_rudClosed β).insert
      (pair_mem_S ((toZFSet_mem_S hβ).mpr ht) (state_of_history d hβ ht hm)) hm
  | limit τ hl ih =>
    have hs : S τ ∈ S β := by
      rw [← C_eq_S hl]
      exact (C_mem_S hβ).mpr hτ
    rw [← run_limitCode d hl (fun ν hν => ih ν hν hl hν)]
    exact RudExpr.run_mem (S_rudClosed β) hs

theorem value_mem_S (hβ : IsSuccLimit β) (hτ : τ < β) :
    value d τ ∈ S β :=
  state_of_history d hβ hτ (history_mem_S d hβ hτ)

def At (i y : Obj β) : Prop :=
  ∃ h : Obj β, i.val.IsOrdinal ∧ h.val = replay d h.val i.val ∧
    y.val = row d h.val i.val

theorem at_iff {i y : Obj β} (hβ : IsSuccLimit β) :
    At d i y ↔ ∃ ν < β, i.val = ν.toZFSet ∧ y.val = value d ν := by
  constructor
  · rintro ⟨h, hi, hh, hy⟩
    have he := hi.toZFSet_rank_eq
    rw [← he] at hh hy
    rw [(replay_iff d).mp hh, row_history d le_rfl] at hy
    exact ⟨i.val.rank, (rank_lt_of_mem i.property).trans_eq (rank_S hβ), he.symm, hy⟩
  · rintro ⟨ν, hν, hi, hy⟩
    refine ⟨⟨_, history_mem_S d hβ hν⟩, ?_⟩
    rw [hi, hy]
    exact ⟨isOrdinal_toZFSet _, (replay_iff d).mpr rfl, (row_history d le_rfl).symm⟩

section Definability

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {h i y : Γ → Obj β}

theorem bounded_binary (e : RudExpr 2) (hh : Term v h) (hi : Term v i)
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

theorem at_native (hi : Term v i) (hy : Term v y) :
    SigmaOne Mem v (fun w => At d (i w) (y w)) :=
  .ex (.matrix ((Bounded.ordinal hi.lift).conj
    ((bounded_binary (replayCode d) .last hi.lift .last).conj
    (bounded_binary (rowCode d) .last hi.lift hy.lift))))

end Definability

end

end OrdinalRecursion.Auxiliary
