module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Supports
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Positive
public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.Products

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Eval Approximates

universe u
variable {β μ : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  {X : Obj β → Prop} {E : Obj β → Obj β → Prop}
  {F : Obj β → Obj β → Obj β → Prop} {D : Obj β}

include h in
theorem small_native : Native1 Mem (@Small β) := fits_native h (projectum_le h)

include h l in
theorem Small.table (d : Small D) (e : Approximates E F) (a : Obj β) :
    ∃ T, Table F a D T := by
  obtain ⟨K, H, k, inj⟩ := d
  obtain ⟨μ, hm, rfl⟩ := (cut_iff h (projectum_le h) K).mp k
  let K := point h (hm.trans_le (projectum_le h))
  let C := point h (l.trans_le (projectum_le h))
  let R := fun i t => ∃ x, Mem x D ∧ RowAt H x i ∧ Bit F a x t
  have nr : Native2 Mem R := by
    have c := @Term.coord (Obj β) 2
    have b := (e.native.apply (.param a) (c 1).lift.lift .last).conj
      (.matrix (.mem (Term.last (v := coords (α := Obj β) 2)).lift .last))
    exact ((SigmaOne.matrix (.mem .last (.param D))).conj
      ((SigmaOne.matrix (.rowAt (.param H) .last (c 0).lift)).conj b.ex)).ex
  let Q := fun z => ∃ x, Mem x D ∧ ∃ t, Mem t C ∧ z = pair x t ∧
    ∃ i, Mem i K ∧ RowAt H x i ∧ Cut μ i ∧ Cut (sigmaOneCof β) t ∧ R i t
  have b : Bounded Mem (coords 1) (fun w => Q (w 0)) := by
    have z := @Term.coord (Obj β) 1 0
    have x := (Term.last (v := coords (α := Obj β) 1)).lift
    have t := Term.last (v := Bind (coords (α := Obj β) 1))
    have u := (high_ordinal_trace h).bounded_binary h hm l nr .last t.lift
    have g := (Term.param K).simple.bex ((Bounded.rowAt (.param H) x.lift .last).conj u)
    exact (Term.param D).simple.bex ((Term.param C).simple.bex
      ((z.lift.lift.simple.eq (simple_pair x.simple t.simple)).conj g))
  obtain ⟨T, f⟩ := b.separate (p := Q) (productObj D C)
  refine ⟨T, fun z => ?_⟩
  rw [f]
  constructor
  · rintro ⟨_, x, m, t, n, rfl, i, c, r, _, _, y, p, s, v⟩
    obtain rfl := (inj.2 x m y p i c i c r s).mpr rfl
    exact ⟨x, t, rfl, m, n, v⟩
  · rintro ⟨x, t, rfl, m, n, v⟩
    obtain ⟨i, c, r⟩ := inj.1 x m
    exact ⟨productObj_iff.mpr ⟨x, t, rfl, m, n⟩, x, m, t, n, rfl,
      i, c, r, c, n, x, m, r, v⟩

include h l in
theorem table_reject {Γ : Type (u+1)} {v : Scope Γ (Obj β)} (e : Approximates E F)
    {a D T : Γ → Obj β} (ha : Term v a) (hd : Term v D) (ht : Term v T) :
    SigmaOne Mem v (fun w => ¬ Table F (a w) (D w) (T w)) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let B := point h (l.trans_le (projectum_le h))
  have x := Term.last (v := v)
  have i := Term.last (v := Bind v)
  have m := (Eval.simple_pair x.lift.lift.simple i.lift.simple).mem ht.lift.lift.lift.simple
  have q := (Pairing.bounded_equiv m (.mem x.lift.lift .last)).neg
  have fail := ((SigmaOne.matrix (.mem x.lift.lift hd.lift.lift.lift)).conj
    ((e.native.apply ha.lift.lift.lift i.lift .last).conj (.matrix q))).ex.ex.ex
  apply ((SigmaOne.matrix (bounded_relationOn hd (.param B) ht).neg).disj fail).congr
  intro w
  rw [e.table_iff (B := B) rfl]
  simp only [not_and_or, not_forall, exists_prop]

include h l in
theorem strict_small_rows (n : Native2 Mem E) :
    StrictGraph Mem (fun a D => Small D ∧ positive (E a) D) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨F, e⟩ := native_stages h n
  let C := point h (l.trans_le (projectum_le h))
  have a := (@Term.coord (Obj β) 2 0).lift
  have D := (@Term.coord (Obj β) 2 1).lift
  have T := Term.last (v := coords (α := Obj β) 2)
  have x := Term.last (v := Bind (coords (α := Obj β) 2))
  have i := Term.last (v := Bind (Bind (coords (α := Obj β) 2)))
  have ok := (SigmaTwo.rejection (table_reject h l e a D T)).congr fun _ => not_not
  have covers := D.simple.ball ((Term.param C).simple.bex
    ((simple_pair x.lift.simple i.simple).mem T.lift.lift.simple))
  refine (((small_native h).apply (.coord 1)).strict.conj
    (ok.conj (SigmaOne.matrix covers).strict).ex).congr ?_
  intro w
  apply and_congr_right
  intro d
  constructor
  · exact fun ⟨_, t, b⟩ => (e.covers_iff t).mp b
  · intro p
    obtain ⟨T, t⟩ := d.table h l e (w 0)
    exact ⟨T, t, (e.covers_iff t).mpr p⟩

include h l in
theorem strict_small_positive (a : Native1 Mem X) :
    StrictPredicate Mem (fun P => Small P ∧ positive X P) :=
  (strict_small_rows h l (E := fun _ x => X x) (a.apply (.coord 1))).apply
    (.param (ops h).empty) (.coord 0)

end OrdinalRecursion.Splitting
