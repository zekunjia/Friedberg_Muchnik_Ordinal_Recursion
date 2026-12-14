module

public import Friedberg_Muchnik_Ordinal_Recursion.PairSingleSpec
public import Friedberg_Muchnik_Ordinal_Recursion.ShortOrdinal
public import Friedberg_Muchnik_Ordinal_Recursion.CheckingCertificate
public import Friedberg_Muchnik_Ordinal_Recursion.HighObjects
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order ZFSet High

universe u
variable {β : Ordinal.{u}} {E P : Obj β → Obj β → Prop}
  {Γ : Type (u+1)} {v : Scope Γ (Obj β)} {a b c d : Γ → Obj β}

theorem Native2.on_simple (n : Native2 Mem E) (ha : Simple v a) (hb : Simple v b) :
    SigmaOne Mem v (fun w => E (a w) (b w)) := by
  refine SigmaOne.subst_simple n (f := fun w => ![a w, b w]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ha
  · exact hb

theorem Native3.on_simple {F : Obj β → Obj β → Obj β → Prop}
    (n : Native3 Mem F) (ha : Simple v a) (hb : Simple v b) (hc : Simple v c) :
    SigmaOne Mem v (fun w => F (a w) (b w) (c w)) := by
  refine SigmaOne.subst_simple n (f := fun w => ![a w, b w, c w]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem Native4.on_simple {F : Obj β → Obj β → Obj β → Obj β → Prop}
    (n : Native4 Mem F) (ha : Simple v a) (hb : Simple v b)
    (hc : Simple v c) (hd : Simple v d) :
    SigmaOne Mem v (fun w => F (a w) (b w) (c w) (d w)) := by
  refine SigmaOne.subst_simple n (f := fun w => ![a w, b w, c w, d w]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem StrictGraph.certify (h : IsSuccLimit β) (l : CofBelow β) (p : Presentation E)
    (n : StrictGraph Mem P) :
    ∃ C : Obj β → Obj β → Obj β → Prop,
      Native3 Mem (fun x y w => ¬C x y w) ∧
      (∀ x y w, C x y w → P x y) ∧
      (∀ x y z w u, C x y w → C x z u → y = z ∧ w = u) ∧
      (∀ x, (∃ y, P x y) → ∃ y w, C x y w) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  obtain ⟨R, r, dom, read⟩ := n.leading h
  obtain ⟨T, t, u, ok⟩ := r.certificateWith h l p.native p.list p.total
  let C := fun x y w => ¬(T x w ∨ ∃ a, E (fst w) a ∧ fst a ≠ y)
  have valid (x y w) (g : C x y w) : ¬T x w := fun e => g (.inl e)
  have loc (x w) (g : ¬T x w) : ∃ a, E (fst w) a ∧ P x (fst a) := by
    obtain ⟨i, b, a, rfl, e, f⟩ := ok x w g
    obtain ⟨j, v, rfl, q⟩ := read _ _ f
    rw [fst_pair]
    exact ⟨_, e, by rw [fst_pair]; exact q⟩
  have unique (x y w a) (g : C x y w) (e : E (fst w) a) : fst a = y :=
    Classical.byContradiction fun ne => g (.inr ⟨a, e, ne⟩)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · have a := @Term.coord (Obj β) 3
    have e := p.native.on_simple (simple_fst (a 2).lift.simple) Term.last.simple
    have f := (simple_fst (Term.last (v := coords (α := Obj β) 3)).simple).eq
      (a 1).lift.simple
    exact ((t.apply (a 0) (a 2)).disj (e.conj (.matrix f.neg)).ex).congr
      (fun _ => not_not.symm)
  · intro x y w g
    obtain ⟨a, e, q⟩ := loc _ _ (valid x y w g)
    rwa [← unique _ _ _ _ g e]
  · intro x y z w v g b
    obtain ⟨a, e, q⟩ := loc _ _ (valid x y w g)
    obtain rfl := (u x (dom x ⟨_, q⟩)).unique (valid x y w g) (valid x z v b)
    exact ⟨(unique _ _ _ _ g e).symm.trans (unique _ _ _ _ b e), rfl⟩
  · intro x e
    obtain ⟨w, m, _⟩ := u x (dom x e)
    obtain ⟨a, r, _⟩ := loc _ _ m
    refine ⟨fst a, w, ?_⟩
    rintro (g | ⟨b, f, ne⟩)
    · exact m g
    · exact ne (congrArg fst (p.list.single _ _ _ f r))

namespace Single

abbrev Checked (β : Ordinal.{u}) := Obj β → Obj β → Obj β → Obj β → Obj β → Prop

structure Certificate (P : Instruction β) (C : Checked β) : Prop where
  rejection : Native5 Mem (fun z n G Y w => ¬ C z n G Y w)
  sound : ∀ z n G Y w, C z n G Y w → P z n G Y
  unique : ∀ z n G Y X w u, C z n G Y w → C z n G X u → Y = X ∧ w = u
  total : ∀ z n G, (∃ Y, P z n G Y) → ∃ Y w, C z n G Y w

noncomputable def input (z n G : Obj β) := Eval.pair z (Eval.pair n G)

theorem certificate (h : IsSuccLimit β) (l : CofBelow β) (e : Presentation E)
    {R : Instruction β} (n : SigmaTwo Mem (coords 4) (fun w => R (w 0) (w 1) (w 2) (w 3))) :
    ∃ C, Certificate R C := by
  let P := fun x y => R (fst x) (fst (snd x)) (snd (snd x)) y
  have ns : StrictGraph Mem P := by
    have t := @Term.coord (Obj β) 2
    refine n.subst_simple (f := fun w : Fin 2 → Obj β =>
      ![fst (w 0), fst (snd (w 0)), snd (snd (w 0)), w 1]) ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact simple_fst (t 0).simple
    · exact simple_fst (simple_snd (t 0).simple)
    · exact simple_snd (simple_snd (t 0).simple)
    · exact (t 1).simple
  have eq (z n G Y) : P (input z n G) Y ↔ R z n G Y := by
    simp only [P, input, fst_pair, snd_pair]
  obtain ⟨F, b, s, u, t⟩ := ns.certify h l e
  refine ⟨fun z n G Y w => F (input z n G) Y w, ?_, ?_, ?_, ?_⟩
  · have c := @Term.coord (Obj β) 5
    exact b.on_simple (Eval.simple_pair (c 0).simple (Eval.simple_pair (c 1).simple (c 2).simple))
      (c 3).simple (c 4).simple
  · exact fun _ _ _ _ _ g => (eq _ _ _ _).mp (s _ _ _ g)
  · exact fun _ _ _ _ _ _ _ g b => u _ _ _ _ _ g b
  · rintro _ _ _ ⟨_, g⟩
    exact t _ ⟨_, (eq _ _ _ _).mpr g⟩

end Single

end

end OrdinalRecursion
