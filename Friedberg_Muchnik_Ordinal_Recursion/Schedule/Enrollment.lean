module

public import Friedberg_Muchnik_Ordinal_Recursion.Display.TotalStrict
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.Approximation

@[expose] public section

namespace OrdinalRecursion

open Order Ordinal ZFSet

universe u

def Strict4 {α : Type u} (R : α → α → Prop) (P : α → α → α → α → Prop) : Prop :=
  SigmaTwo R (coords 4) (fun w => P (w 0) (w 1) (w 2) (w 3))

theorem Strict4.apply {α Γ : Type u} {R : α → α → Prop} {P : α → α → α → α → Prop}
    {v : Scope Γ α} {a b c d : Γ → α}
    (p : Strict4 R P) (ha : Term v a) (hb : Term v b) (hc : Term v c) (hd : Term v d) :
    SigmaTwo R v (fun w => P (a w) (b w) (c w) (d w)) := by
  refine SigmaTwo.subst p (f := fun w => ![a w, b w, c w, d w]) ?_
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ha (fun j => ?_) i
  refine Fin.cases hb (fun k => ?_) j
  refine Fin.cases hc (fun r => ?_) k
  exact Fin.cases hd (fun o => Fin.elim0 o) r

namespace Schedule

variable {β : Ordinal.{u}} (h : IsSuccLimit β)

noncomputable def obj (t : StrictCofinalityIndex β) : Obj β :=
  point h (t.property.trans_le (Approximation.cap h))

theorem obj_mem (i j : StrictCofinalityIndex β) : Mem (obj h i) (obj h j) ↔ i < j :=
  point_mem h _ _

theorem obj_eq (i j : StrictCofinalityIndex β) : obj h i = obj h j ↔ i = j :=
  (point_eq h _ _).trans Subtype.val_inj

theorem obj_cut (i : StrictCofinalityIndex β) : Cut (kappa β) (obj h i) :=
  (cut_point h _).2 i.property

theorem of_cut {x : Obj β} (t : Cut (kappa β) x) : ∃ i : StrictCofinalityIndex β, x = obj h i := by
  obtain ⟨i, hi, e⟩ := (cut_iff h (Approximation.cap h) x).1 t
  exact ⟨⟨i, hi⟩, e⟩

noncomputable def start : StrictCofinalityIndex β := ⟨0, (kappa_limit h).pos⟩

noncomputable def next (i : StrictCofinalityIndex β) : StrictCofinalityIndex β :=
  ⟨succ i.val, (kappa_limit h).succ_lt i.property⟩

theorem next_gt (i : StrictCofinalityIndex β) : i < next h i := lt_succ i.val

theorem next_le (i j : StrictCofinalityIndex β) : next h i ≤ j ↔ i < j :=
  (show succ i.val ≤ j.val ↔ i.val < j.val from succ_le_iff)

theorem eq_zero (i : StrictCofinalityIndex β) : obj h i = zeroObj h ↔ i = start h :=
  obj_eq h i (start h)

structure Catalog where
  entry : Obj β → Obj β → Prop
  value : StrictCofinalityIndex β → Obj β
  strict : StrictGraph Mem entry
  list : ListsLevel (kappa β) entry
  read : ∀ j x, entry (obj h j) x ↔ value j = x

theorem Catalog.onto (C : Catalog h) (x : Obj β) : ∃ j, C.value j = x := by
  obtain ⟨y, u⟩ := C.list.onto x
  obtain ⟨j, rfl⟩ := of_cut h (C.list.domain _ _ u)
  exact ⟨j, (C.read _ _).1 u⟩

theorem catalog (l : CofBelow β) (s : theta β ≤ kappa β) : Nonempty (Catalog h) := by
  have a := total_strict_list h l
  rw [max_eq_left s] at a
  obtain ⟨_, E, n, e, t⟩ := a
  have all (i : StrictCofinalityIndex β) := t _ (obj_cut h i)
  exact ⟨⟨E, fun i => (all i).choose, n, e, fun i x =>
    ⟨fun m => (all i).unique (all i).choose_spec.1 m,
      fun eq => eq ▸ (all i).choose_spec.1⟩⟩⟩

structure Enrollment where
  length : Ordinal.{u}
  bound : length ≤ kappa β
  cardinal : MCardinal β length
  infinite : ω ≤ length
  accept : Obj β → Obj β → Obj β → Obj β → Prop
  decline : Obj β → Obj β → Obj β → Prop
  positive : Strict4 Mem accept
  negative : Strict3 Mem decline
  enabled : StrictCofinalityIndex β → StrictCofinalityIndex β → StrictCofinalityIndex β → Prop
  descriptor : StrictCofinalityIndex β → StrictCofinalityIndex β → Obj β
  yes : ∀ j a n e, j.val < length →
    (accept (obj h j) (obj h a) (obj h n) e ↔ enabled j a n ∧ descriptor j a = e)
  no : ∀ j a n, j.val < length →
    (decline (obj h j) (obj h a) (obj h n) ↔ ¬ enabled j a n)
  cover : ∀ e, ∃ j a n, j.val < length ∧ descriptor j a = e ∧
    ∀ t, n ≤ t → enabled j a t
  late : ∀ j, j.val < length → ∃ n u, ∀ a t, n ≤ t → enabled j a t → a ≤ u
  regime : (theta β = kappa β ∧ length = Approximation.tau β) ∨
    (length = theta β ∧ theta β < kappa β ∧ ∀ j a n, enabled j a n → a = start h)

end Schedule
end OrdinalRecursion
