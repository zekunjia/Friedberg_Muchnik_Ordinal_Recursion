module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Stages
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.AlephHeight.Addition

@[expose] public section

open Ordinal Order ZFSet

universe u

variable {α β τ ν : Ordinal.{u}} {x a b i g : ZFSet.{u}}

theorem mem_sum : x ∈ (α + ν).toZFSet ↔ x ∈ α.toZFSet ∨
    ∃ j < ν, x = (α + j).toZFSet := by
  constructor
  · intro p
    obtain ⟨j, hj, rfl⟩ := mem_toZFSet_iff.mp p
    rcases lt_or_ge j α with t | t
    · exact .inl (toZFSet_mem_toZFSet_iff.mpr t)
    have q := Ordinal.add_sub_cancel_of_le t
    exact .inr ⟨j - α, (add_lt_add_iff_left α).mp (q.trans_lt hj), congrArg toZFSet q.symm⟩
  · rintro (m | ⟨j, hj, rfl⟩)
    · exact toZFSet_subset_toZFSet_iff.mpr le_self_add m
    · exact toZFSet_mem_toZFSet_iff.mpr ((add_lt_add_iff_left α).mpr hj)

noncomputable def history (α τ : Ordinal.{u}) :=
  ZFSet.range fun j : Set.Iio τ => ZFSet.pair j.val.toZFSet (α + j.val).toZFSet

theorem mem_history : x ∈ history α τ ↔
    ∃ j < τ, x = ZFSet.pair j.toZFSet (α+j).toZFSet := by
  rw [history, mem_range]
  exact ⟨fun ⟨j, e⟩ => ⟨j.val, j.property, e.symm⟩, fun ⟨j, t, e⟩ => ⟨⟨j, t⟩, e.symm⟩⟩

theorem history_zero (α : Ordinal.{u}) : history α 0 = ∅ := by
  ext
  simp [mem_history]

theorem history_succ (α τ : Ordinal.{u}) :
    history α (τ + 1) = insert (ZFSet.pair τ.toZFSet (α + τ).toZFSet) (history α τ) := by
  ext
  rw [mem_history, mem_insert_iff, mem_history]
  constructor
  · rintro ⟨j, t, rfl⟩
    rcases (lt_succ_iff.mp t).eq_or_lt with rfl | lt
    · exact .inl rfl
    · exact .inr ⟨j, lt, rfl⟩
  · rintro (rfl | ⟨j, t, rfl⟩)
    · exact ⟨_, lt_succ τ, rfl⟩
    · exact ⟨j, t.trans (lt_succ τ), rfl⟩

theorem ternary_comp {n : ℕ} (e : RudExpr 3) (a b c : RudExpr n)
    (v : Fin n → ZFSet.{u}) :
    (RudExpr.comp e ![a, b, c]).eval v = e.eval ![a.eval v, b.eval v, c.eval v] := by
  rw [RudExpr.eval]
  congr 1
  funext j
  fin_cases j <;> rfl

def rowCode : RudExpr 3 :=
  .join (.var 0) (.overPairs (.var 1) (.ifMem (.var 1) (.var 4) (.sing (.var 0))))

noncomputable def row (a g i : ZFSet.{u}) := rowCode.eval ![a, g, i]

theorem mem_row : x ∈ row a g i ↔ x ∈ a ∨ ∃ j, ZFSet.pair j x ∈ g ∧ j ∈ i := by
  simp only [row, rowCode, RudExpr.eval_join, mem_union, RudExpr.mem_overPairs,
    RudExpr.mem_ifMem, RudExpr.eval_sing, mem_singleton]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨j, z, p, t, rfl⟩
    exact ⟨j, p, t⟩
  · rintro ⟨j, p, t⟩
    exact ⟨j, x, p, t, rfl⟩

def replayCode : RudExpr 3 :=
  .bUnion (.var 2) (.sing (.orderedPair (.var 0) (.comp rowCode ![.var 1, .var 2, .var 0])))

noncomputable def replay (a g b : ZFSet.{u}) := replayCode.eval ![a, g, b]

theorem mem_replay : x ∈ replay a g b ↔ ∃ j ∈ b, x = ZFSet.pair j (row a g j) := by
  simp only [replay, replayCode, RudExpr.mem_eval_bUnion, RudExpr.eval_sing, mem_singleton,
    RudExpr.eval_orderedPair, ternary_comp]
  rfl

theorem row_history (le : ν ≤ τ) :
    row α.toZFSet (history α τ) ν.toZFSet = (α+ν).toZFSet := by
  ext
  rw [mem_row, mem_sum]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i, hg, hi⟩
    obtain ⟨j, t, rfl⟩ := mem_toZFSet_iff.mp hi
    obtain ⟨k, _, e⟩ := mem_history.mp hg
    obtain ⟨rfl, s⟩ := (pair_inj.mp e).imp_left (fun e => toZFSet_injective e)
    exact ⟨_, t, s⟩
  · rintro ⟨j, t, rfl⟩
    exact ⟨j.toZFSet, mem_history.mpr ⟨j, t.trans_le le, rfl⟩, toZFSet_mem_toZFSet_iff.mpr t⟩

theorem row_of_replay (e : g = replay α.toZFSet g τ.toZFSet) (lt : ν < τ) :
    row α.toZFSet g ν.toZFSet = (α+ν).toZFSet := by
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
    ext
    rw [mem_row, mem_sum]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨i, hg, hi⟩
      obtain ⟨j, t, rfl⟩ := mem_toZFSet_iff.mp hi
      rw [e] at hg
      obtain ⟨k, _, eq⟩ := mem_replay.mp hg
      obtain ⟨rfl, s⟩ := pair_inj.mp eq
      exact ⟨j, t, s.trans (ih j t (t.trans lt))⟩
    · rintro ⟨j, t, rfl⟩
      refine ⟨j.toZFSet, ?_, toZFSet_mem_toZFSet_iff.mpr t⟩
      rw [e, mem_replay]
      exact ⟨_, toZFSet_mem_toZFSet_iff.mpr (t.trans lt), pair_inj.mpr
        ⟨rfl, (ih j t (t.trans lt)).symm⟩⟩

theorem replay_iff : g = replay α.toZFSet g τ.toZFSet ↔ g = history α τ := by
  constructor
  · intro e
    ext
    rw [e, mem_replay, mem_history]
    constructor
    · rintro ⟨j, t, rfl⟩
      obtain ⟨i, u, rfl⟩ := mem_toZFSet_iff.mp t
      exact ⟨i, u, by rw [row_of_replay e u]⟩
    · rintro ⟨i, u, rfl⟩
      exact ⟨_, toZFSet_mem_toZFSet_iff.mpr u, by rw [row_of_replay e u]⟩
  · rintro rfl
    ext
    rw [mem_history, mem_replay]
    constructor
    · rintro ⟨i, u, rfl⟩
      exact ⟨_, toZFSet_mem_toZFSet_iff.mpr u, by rw [row_history u.le]⟩
    · rintro ⟨j, t, rfl⟩
      obtain ⟨i, u, rfl⟩ := mem_toZFSet_iff.mp t
      exact ⟨i, u, by rw [row_history u.le]⟩

def limitCode : RudExpr 3 :=
  .bUnion (.var 1) (.bUnion (.var 3)
    (.ifEq (.var 0) (.comp replayCode ![.var 2, .var 0, .var 1])
      (.sing (.orderedPair (.var 1) (.comp rowCode ![.var 2, .var 0, .var 1])))))

theorem mem_limitCode {T : ZFSet.{u}} :
    x ∈ limitCode.eval ![a, b, T] ↔ ∃ i ∈ b, ∃ g ∈ T,
      g = replay a g i ∧ x = ZFSet.pair i (row a g i) := by
  simp only [limitCode, RudExpr.mem_eval_bUnion, RudExpr.mem_ifEq, RudExpr.eval_sing,
    mem_singleton, RudExpr.eval_orderedPair, ternary_comp]
  rfl

theorem limitCode_eq (ih : ∀ i < τ, history α i ∈ S (α + τ)) :
    limitCode.eval ![α.toZFSet, τ.toZFSet, S (α + τ)] = history α τ := by
  ext
  rw [mem_limitCode, mem_history]
  constructor
  · rintro ⟨i, m, g, _, e, rfl⟩
    obtain ⟨j, t, rfl⟩ := mem_toZFSet_iff.mp m
    rw [replay_iff.mp e, row_history le_rfl]
    exact ⟨j, t, rfl⟩
  · rintro ⟨j, t, rfl⟩
    exact ⟨_, toZFSet_mem_toZFSet_iff.mpr t, _, ih j t, replay_iff.mpr rfl,
      by rw [row_history le_rfl]⟩

theorem history_mem_S (h : IsSuccLimit β) (lt : α + τ < β) :
    history α τ ∈ S β := by
  induction τ using Ordinal.limitRecOn generalizing β with
  | zero => rw [history_zero]; exact empty_mem_S h
  | add_one τ ih =>
    have ht := ((add_lt_add_iff_left α).mpr (lt_succ τ)).trans lt
    rw [history_succ]
    exact (S_rudClosed β).insert (pair_mem_S
      ((toZFSet_mem_S h).mpr (le_add_self.trans_lt ht))
      ((toZFSet_mem_S h).mpr ht)) (ih h ht)
  | limit τ l ih =>
    have g := isSuccLimit_add α l
    have sub : S (α + τ) ∈ S β := by
      rw [← C_eq_S g]
      exact (C_mem_S h).mpr lt
    rw [← limitCode_eq (fun j hj => ih j hj g ((add_lt_add_iff_left α).mpr hj))]
    apply S_rudClosed
    intro j
    fin_cases j
    · exact (toZFSet_mem_S h).mpr (le_self_add.trans_lt lt)
    · exact (toZFSet_mem_S h).mpr (le_add_self.trans_lt lt)
    · exact sub

def Certificate (x y z g : Obj β) : Prop :=
  g.val = replay x.val g.val y.val ∧ z.val = row x.val g.val y.val

theorem cert_iff {x y z g : Obj β} (hx : x.val = α.toZFSet) (hy : y.val = τ.toZFSet) :
    Certificate x y z g ↔ g.val = history α τ ∧ z.val = (α + τ).toZFSet := by
  rw [Certificate, hx, hy, replay_iff]
  exact and_congr_right fun e => by rw [e, row_history le_rfl]

def Sum (x y z : Obj β) : Prop :=
  Cut β x ∧ Cut β y ∧ ∃ g, Certificate x y z g

theorem sum_iff (h : IsSuccLimit β) {x y z : Obj β} :
    Sum x y z ↔ ∃ α < β, ∃ τ < β,
      x.val = α.toZFSet ∧ y.val = τ.toZFSet ∧ z.val = (α + τ).toZFSet := by
  constructor
  · rintro ⟨m, p, g, v⟩
    obtain ⟨i, hi, e⟩ := mem_toZFSet_iff.mp m
    obtain ⟨j, hj, f⟩ := mem_toZFSet_iff.mp p
    exact ⟨i, hi, j, hj, e.symm, f.symm, ((cert_iff e.symm f.symm).mp v).2⟩
  · rintro ⟨i, hi, j, hj, e, f, r⟩
    have lt := (toZFSet_mem_S h).mp (r ▸ z.property : (i+j).toZFSet ∈ S β)
    exact ⟨mem_toZFSet_iff.mpr ⟨i, hi, e.symm⟩, mem_toZFSet_iff.mpr ⟨j, hj, f.symm⟩,
      ⟨_, history_mem_S h lt⟩, (cert_iff e f).mpr ⟨rfl, r⟩⟩

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {X Y Z G : Γ → Obj β}

theorem bounded_ternary (e : RudExpr 3) (x : Term v X) (y : Term v Y)
    (z : Term v Z) (g : Term v G) :
    Bounded Mem v (fun w => (G w).val = e.eval ![(X w).val, (Y w).val, (Z w).val]) := by
  have b : ∀ j : Fin 3, Term v (fun w => ![X w, Y w, Z w] j) := by
    intro j
    fin_cases j
    · exact x
    · exact y
    · exact z
  apply (e.bounded_graph (a := fun w => ![X w, Y w, Z w]) b g).congr
  intro w
  rw [← Subtype.val_inj]
  have he : (fun j => (![X w, Y w, Z w] j).val) = ![(X w).val, (Y w).val, (Z w).val] := by
    funext j
    fin_cases j <;> rfl
  rw [← he]
  rfl

theorem bounded_cert (x : Term v X) (y : Term v Y) (z : Term v Z) (g : Term v G) :
    Bounded Mem v (fun w => Certificate (X w) (Y w) (Z w) (G w)) :=
  (bounded_ternary replayCode x g y g).conj (bounded_ternary rowCode x g y z)

theorem sum_native (h : IsSuccLimit β) : Native3 Mem (@Sum β) :=
  (SigmaOne.matrix (Bounded.cut h le_rfl (.coord 0))).conj
    ((SigmaOne.matrix (Bounded.cut h le_rfl (.coord 1))).conj
      (SigmaOne.matrix (bounded_cert (Term.coord 0).lift (Term.coord 1).lift
        (Term.coord 2).lift .last)).ex)

end
end
end OrdinalRecursion.AlephHeight.Addition
