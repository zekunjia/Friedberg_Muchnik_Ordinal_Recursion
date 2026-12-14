module

public import Friedberg_Muchnik_Ordinal_Recursion.LongSnapshot

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet High Schedule

universe u

variable {β : Ordinal.{u}} {Γ : Type (u+1)} {v : Scope Γ (Obj β)} {D : Γ → Obj β}
  {x y z s : Obj β}

noncomputable def select (h : IsSuccLimit β) (D : Obj β) (P : Obj β → Prop) : Obj β := by
  classical
  exact if e : ∃ X, ∀ x, Mem x X ↔ Mem x D ∧ P x then e.choose else zeroObj h

theorem mem_select (h : IsSuccLimit β) (D : Obj β) {P : Obj β → Prop}
    (p : Bounded Mem (coords 1) (fun w => P (w 0))) :
    Mem x (select h D P) ↔ Mem x D ∧ P x := by
  have a := p.separate (p := P) D
  simp only [select, a, ↓reduceDIte]
  exact a.choose_spec _

theorem at_bounded {P : Γ → Obj β → Prop}
    (p : Bounded Mem (Bind v) (fun w => P w.1 w.2)) (a : Γ) :
    Bounded Mem (coords 1) (fun w => P a (w 0)) := by
  refine p.subst (f := fun w : Fin 1 → Obj β => (a, w 0)) ?_
  intro g r
  cases r with
  | last => exact .coord 0
  | prev _ =>
    rename_i x _
    exact .param (x a)

theorem simple_select (h : IsSuccLimit β) {P : Γ → Obj β → Prop} (hd : Simple v D)
    (p : Bounded Mem (Bind v) (fun w => P w.1 w.2)) :
    Simple v (fun w => select h (D w) (P w)) := by
  intro Δ s f hf q hq
  refine ((hd.subst hf).ball ((p.subst (Subst.bind hf)).implies hq)).congr ?_
  intro w
  simp only [mem_select h (D (f w)) (P := P (f w)) (at_bounded p (f w)), and_imp]

theorem selection_small (h : IsSuccLimit β) (l : CofBelow β) (cs : Cut (projectum β) s)
    {X : Obj β} (sub : ∀ x, Mem x X → Mem x (productObj (productObj s s) s)) :
    Mem X (pool h l) := by
  obtain ⟨i, hi, rfl⟩ := (cut_iff h (projectum_le h) _).mp cs
  obtain ⟨δ, hd, id, w, c⟩ := l.unbounded_cardinals h hi
  have lim := c.isSuccLimit h w
  apply reflect_subset_of_le_projectum h (uniformization h)
    (projectum_mCardinal h (l.proper h)) le_rfl lim hd X.property
  have small (z : Obj β) (m : Cut i z) : z.val ∈ S δ := by
    obtain ⟨j, t, e⟩ := mem_toZFSet_iff.mp m
    rw [← e]
    exact (toZFSet_mem_S lim).mpr (t.trans id)
  intro a ha
  let z := objOfMem (y := X) ha
  obtain ⟨u, r, e, mu, mr⟩ := productObj_iff.mp (sub z ha)
  obtain ⟨x, y, rfl, mx, my⟩ := productObj_iff.mp mu
  change z.val ∈ S δ
  rw [e]
  exact pair_mem_S (pair_mem_S (small _ mx) (small _ my)) (small _ mr)

abbrev Ternary (β : Ordinal.{u}) := Obj β → Obj β → Obj β → Prop

def OnCell (P : Ternary β) (x : Obj β) : Prop := P (fst (fst x)) (snd (fst x)) (snd x)

noncomputable def cube (h : IsSuccLimit β) (s : Obj β) (P : Ternary β) :=
  select h (productObj (productObj s s) s) (OnCell P)

theorem simple_cube (h : IsSuccLimit β) {P : Γ → Ternary β} (hd : Simple v D)
    (p : Bounded Mem (Bind v) (fun w => OnCell (P w.1) w.2)) :
    Simple v (fun w => cube h (D w) (P w)) :=
  simple_select h (P := fun w => OnCell (P w)) (simple_product (simple_product hd hd) hd) p

theorem cube_small (h : IsSuccLimit β) (l : CofBelow β) (cs : Cut (projectum β) s)
    {P : Ternary β} (p : Bounded Mem (coords 1) (fun w => OnCell P (w 0))) :
    Mem (cube h s P) (pool h l) :=
  selection_small h l cs fun _ m => ((mem_select h _ (P := OnCell P) p).mp m).1

theorem cube_iff (h : IsSuccLimit β) (s : Obj β) {P : Ternary β}
    (p : Bounded Mem (coords 1) (fun w => OnCell P (w 0))) :
    RowAt (cube h s P) (Eval.pair x y) z ↔ Mem x s ∧ Mem y s ∧ Mem z s ∧ P x y z := by
  have e : orderedObj (Eval.pair x y) z = Eval.pair (Eval.pair x y) z :=
    Subtype.ext (orderedObj_val _ _)
  rw [RowAt, e, cube, mem_select h _ (P := OnCell P) p]
  have d : Mem (Eval.pair (Eval.pair x y) z) (productObj (productObj s s) s) ↔
      (Mem x s ∧ Mem y s) ∧ Mem z s :=
    pair_mem_prod.trans (and_congr pair_mem_prod Iff.rfl)
  simp only [d, OnCell, fst_pair, snd_pair, and_assoc]

end
end OrdinalRecursion.Long
