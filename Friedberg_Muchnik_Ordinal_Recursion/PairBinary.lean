module

public import Friedberg_Muchnik_Ordinal_Recursion.PairRecursion
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Decision

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β α : Ordinal.{u}} {D C H F x y z : Obj β}
  {A : Obj β → Obj β → Obj β → Prop}

theorem Clean.subset (hc : Clean D C H) : H.val ⊆ ZFSet.prod D.val C.val := by
  intro z hz
  obtain ⟨x, hx, y, hy, e⟩ := hc (objOfMem (y := H) hz) hz
  have eq : z = ZFSet.pair x.val y.val := (congrArg Subtype.val e).trans (orderedObj_val x y)
  rw [eq]
  exact pair_mem_prod.mpr ⟨hx, hy⟩

theorem Clean.cut (hc : Clean D C H) (x : Obj β) : Clean x C (Decision.cut x H) := by
  intro z hz
  obtain ⟨i, hi, y, ey, rfl⟩ := mem_cut.mp hz
  exact ⟨i, hi, y, (hc.row ey).2, rfl⟩

theorem Clean.isFunc (hc : Clean D C H) (one : ∀ x, Mem x D → ∃! y, RowAt H x y) :
    IsFunc D.val C.val H.val := by
  refine ⟨hc.subset, ?_⟩
  intro z hz
  let x := objOfMem (y := D) hz
  obtain ⟨y, e, uniq⟩ := one x hz
  refine ⟨y.val, ?_, ?_⟩
  · unfold RowAt Mem at e
    rw [orderedObj_val] at e
    exact e
  · intro w hw
    let t := objOfMem (y := C) (pair_mem_prod.mp (hc.subset hw)).2
    have r : RowAt H x t := by
      unfold RowAt Mem
      rw [orderedObj_val]
      exact hw
    exact congrArg Subtype.val (uniq t r)

theorem Solves.isFunc (h : IsSuccLimit β) (ha : α < β)
    (v : Solves A (point h ha) C H)
    (det : ∀ x, Mem x (point h ha) → ∀ F : Obj β, IsFunc x.val C.val F.val →
      ∃! y, Mem y C ∧ A x F y) :
    IsFunc α.toZFSet C.val H.val := by
  apply v.1.isFunc
  intro x hx
  obtain ⟨i, hi, rfl⟩ := (cut_iff h ha.le x).mp hx
  clear hx
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    let x := point h (hi.trans ha)
    have full : IsFunc x.val C.val (cut x H).val := by
      apply (v.1.cut x).isFunc
      intro j hj
      obtain ⟨k, hk, rfl⟩ := (cut_iff h (hi.trans ha).le j).mp hj
      obtain ⟨y, e, uniq⟩ := ih k hk (hk.trans hi)
      exact ⟨y, cut_row.mpr ⟨hj, e⟩, fun t ht => uniq t (cut_row.mp ht).2⟩
    have mem : Mem x (point h ha) := (point_mem h _ _).mpr hi
    obtain ⟨y, e, uniq⟩ := det x mem _ full
    exact ⟨y, (v.row mem).mpr e, fun t ht => uniq t ((v.row mem).mp ht)⟩

noncomputable def two (h : IsSuccLimit β) := point h (h.succ_lt (h.succ_lt h.pos))

theorem zero_mem_two (h : IsSuccLimit β) : Mem (zeroObj h) (two h) :=
  (point_mem h _ _).mpr ((lt_succ _).trans (lt_succ _))

theorem one_mem_two (h : IsSuccLimit β) : Mem (oneObj h) (two h) :=
  (point_mem h _ _).mpr (lt_succ _)

theorem small_bits (h : IsSuccLimit β) : SmallRows (two h) A :=
  smallRows_of_bound ((projectum_limit h).succ_lt
    ((projectum_limit h).succ_lt (projectum_limit h).pos)) (fun _ he => he)

theorem LocalRule.binary (h : IsSuccLimit β) (l : CofBelow β) (a : LocalRule A)
    (det : ∀ x, Cut (projectum β) x → ∀ F : Obj β, IsFunc x.val (two h).val F.val →
      ∃! y, Mem y (two h) ∧ A x F y) :
    ∃! H : Obj β, Solves A (point h (l.proper h)) (two h) H ∧
      IsFunc (projectum β).toZFSet (two h).val H.val := by
  obtain ⟨H, v, uniq⟩ := a.recursion h l (small_bits h)
  exact ⟨H, ⟨v, v.isFunc h _ det⟩, fun F w => uniq F w.1⟩

theorem LocalRule.bounded_result (a : LocalRule A)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {d c r t : Γ → Obj β}
    (hd : Term v d) (hc : Term v c) (hr : Term v r) (ht : Term v t) :
    Bounded Mem v (fun w => Solves A (d w) (c w) (r w) ∧ t w = table (d w) (r w)) :=
  (a.bounded_solves hd hc hr).conj (ht.simple.eq (simple_table hd.simple hr.simple))

def bit (h : IsSuccLimit β) (P : Obj β → Obj β → Prop) (x F y : Obj β) : Prop :=
  (P x F ∧ y = oneObj h) ∨ (¬P x F ∧ y = zeroObj h)

variable {P : Obj β → Obj β → Prop}

theorem bit_local (h : IsSuccLimit β) (b : Bounded Mem (coords 2)
    (fun w => P (w 0) (w 1))) : LocalRule (bit h P) := by
  have t := @Term.coord (Obj β) 3
  have test : Bounded Mem (coords 3) (fun w => P (w 0) (w 1)) := by
    refine b.subst (f := fun w : Fin 3 → Obj β => ![w 0, w 1]) ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact t 0
    · exact t 1
  exact (test.conj (.eq (t 2) (.param (oneObj h)))).disj
    (test.neg.conj (.eq (t 2) (.param (zeroObj h))))

theorem bit_unique (h : IsSuccLimit β) (P : Obj β → Obj β → Prop) (x F : Obj β) :
    ∃! y, Mem y (two h) ∧ bit h P x F y := by
  by_cases yes : P x F
  · refine ⟨oneObj h, ⟨one_mem_two h, Or.inl ⟨yes, rfl⟩⟩, ?_⟩
    rintro y ⟨_, e | e⟩
    · exact e.2
    · exact (e.1 yes).elim
  · refine ⟨zeroObj h, ⟨zero_mem_two h, Or.inr ⟨yes, rfl⟩⟩, ?_⟩
    rintro y ⟨_, e | e⟩
    · exact (yes e.1).elim
    · exact e.2

theorem Solves.positive (h : IsSuccLimit β)
    (v : Solves (bit h P) D (two h) H) (hx : Mem x D) :
    RowAt H x (oneObj h) ↔ P x (cut x H) := by
  rw [v.2 _ hx _ (one_mem_two h)]
  exact ⟨fun e => (e.resolve_right fun t => zero_ne_one h t.2.symm).1,
    fun t => Or.inl ⟨t, rfl⟩⟩

end

end OrdinalRecursion.Decision
