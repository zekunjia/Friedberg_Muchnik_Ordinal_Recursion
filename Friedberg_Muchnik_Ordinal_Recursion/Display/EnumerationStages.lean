module

public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.ShortNames

@[expose] public section

namespace OrdinalRecursion
open Ordinal Order ZFSet

universe u
variable {β : Ordinal.{u}} {P B D : Obj β → Obj β → Prop}
  {f : Ordinal.{u} → Ordinal.{u}}

namespace Display

def Shown (B : Obj β → Obj β → Prop) (a b k : Obj β) : Prop :=
  Mem k b ∧ ¬ B a k

def Blank (B : Obj β → Obj β → Prop) (a b : Obj β) : Prop :=
  ∀ k, Mem k b → B a k

def Cell (h : IsSuccLimit β) (B D : Obj β → Obj β → Prop) (a b x : Obj β) : Prop :=
  (Blank B a b ∧ x = (ops h).empty) ∨
    ∃ k, Shown B a b k ∧ D k x

theorem blank_strict (h : IsSuccLimit β) (l : CofBelow β) (n : Native2 Mem B) :
    StrictGraph Mem (fun a b => Cut (projectum β) b ∧ Blank B a b) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨F, e⟩ := native_stages h n
  have t := @Term.coord (Obj β) 2
  have bad := e.table_rejection h l (t 0).lift (t 1).lift .last
  have covers := Approximates.covers_bounded h l (t 1).lift .last
  have cut := Bounded.cut h (projectum_le h) (t 1)
  refine ((SigmaOne.strict (.matrix cut)).conj
    ((SigmaTwo.rejection bad).conj (SigmaOne.strict (.matrix covers))).ex).congr ?_
  intro w
  apply and_congr_right
  intro cb
  constructor
  · rintro ⟨T, ok, all⟩
    exact (e.covers_iff (not_not.1 ok)).1 all
  · intro b
    obtain ⟨i, hi, eq⟩ := (cut_iff h (projectum_le h) _).1 cb
    obtain ⟨T, ht⟩ := e.table_ordinal h l hi (w 0)
    rw [← eq] at ht
    exact ⟨T, not_not.2 ht, (e.covers_iff ht).2 b⟩

theorem shown_unique (c : ValueCertificate P B D) (a b b' i j : Obj β)
    (x : Shown B a b i) (y : Shown B a b' j) : i = j := by
  obtain ⟨z, hz⟩ := c.decodes a i x.2
  exact (c.exists_unique a ⟨_, c.sound a i z x.2 hz⟩).unique x.2 y.2

theorem shown_mono (a b b' k : Obj β) (le : b.val ⊆ b'.val) (x : Shown B a b k) :
    Shown B a b' k := ⟨le x.1, x.2⟩

theorem eventually (h : IsSuccLimit β) (c : ValueCertificate P B D)
    (g : StrictMap β (kappa β) (projectum β) f)
    (cof : ∀ j < projectum β, ∃ i < kappa β, j ≤ f i)
    {a y : Obj β} (p : P a y) :
    ∃ i, ∃ hi : i < kappa β, ∃ k, Shown B a (point h ((g.maps i hi).trans_le g.cod)) k := by
  obtain ⟨k, hk, _⟩ := c.exists_unique a ⟨y, p⟩
  obtain ⟨j, hj, rfl⟩ := (cut_iff h g.cod k).1 (c.domain _ _ hk)
  obtain ⟨i, hi, ge⟩ := cof _ ((projectum_limit h).succ_lt hj)
  exact ⟨i, hi, _, (point_mem h _ _).2 (succ_le_iff.1 ge), hk⟩

theorem cell_strict (h : IsSuccLimit β) (l : CofBelow β) (c : ValueCertificate P B D) :
    SigmaTwo Mem (coords 3) (fun w => Cut (projectum β) (w 1) ∧ Cell h B D (w 0) (w 1) (w 2)) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have t := @Term.coord (Obj β) 3
  have cut := Bounded.cut h (projectum_le h) (t 1)
  have box := (blank_strict h l c.bad).apply (t 0) (t 1)
  have inside := Bounded.mem (R := Mem) Term.last (t 1).lift
  have bit := (SigmaOne.strict (.matrix inside)).conj (SigmaTwo.rejection
    (c.bad.apply (t 0).lift .last))
  have yes := (bit.conj (c.read.apply .last (t 2).lift).strict).ex
  have no := box.conj (SigmaOne.strict (.matrix (.eq (t 2) (.param (ops h).empty))))
  refine ((SigmaOne.strict (.matrix cut)).conj (no.disj yes)).congr ?_
  intro w
  exact and_congr_right fun hb => or_congr (and_congr_left fun _ => and_iff_right hb) Iff.rfl

theorem cell_apply (h : IsSuccLimit β) (l : CofBelow β) (c : ValueCertificate P B D)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b x : Γ → Obj β}
    (ha : Term v a) (hb : Term v b) (hx : Term v x) :
    SigmaTwo Mem v (fun w => Cut (projectum β) (b w) ∧ Cell h B D (a w) (b w) (x w)) := by
  refine (cell_strict h l c).subst (f := fun w => ![a w, b w, x w]) ?_
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ha (fun j => ?_) i
  refine Fin.cases hb (fun k => ?_) j
  exact Fin.cases hx (fun o => Fin.elim0 o) k

theorem cell_total (h : IsSuccLimit β) (c : ValueCertificate P B D)
    (single : ∀ a x y, P a x → P a y → x = y) (a b : Obj β) :
    ∃! x, Cell h B D a b x := by
  by_cases blank : Blank B a b
  · refine ⟨_, .inl ⟨blank, rfl⟩, ?_⟩
    rintro y (⟨_, rfl⟩ | ⟨k, s, _⟩)
    · rfl
    · exact (s.2 (blank k s.1)).elim
  · unfold Blank at blank
    push Not at blank
    obtain ⟨k, hk, nk⟩ := blank
    obtain ⟨x, dx⟩ := c.decodes a k nk
    refine ⟨x, .inr ⟨k, ⟨hk, nk⟩, dx⟩, ?_⟩
    rintro y (⟨no, _⟩ | ⟨j, s, dy⟩)
    · exact (nk (no _ hk)).elim
    · exact single a y x (c.sound _ _ _ s.2 dy) (c.sound _ _ _ nk dx)

end Display
end OrdinalRecursion
