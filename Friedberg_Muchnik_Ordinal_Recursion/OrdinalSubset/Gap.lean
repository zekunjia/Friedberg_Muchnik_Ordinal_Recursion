module

public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.Products
public import Friedberg_Muchnik_Ordinal_Recursion.OrdinalSubset.Run
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Sparse

namespace OrdinalRecursion.OrdinalSubset.Construction

@[expose] public section
open Order Ordinal HighOrdinal
open High (snd simple_snd simple_field)
open Eval (pair simple_pair)
universe u
open Balanced renaming isLimit → limit

variable {β : Ordinal.{u}} [Balanced β]

theorem gap (s : Construction β) (n : CofinalityIndex β) (δ : Ordinal.{u}) (lt : δ < projectum β) :
    ∃ x, Cut (projectum β) x ∧ ¬ Cut δ x ∧ ∀ i : Bool, ¬ Entered (s.history n) i x := by
  let R := fun k x => ∃ r, At (s.history n) r ∧ address r = k ∧ High.field 3 r = x
  have sp (k x) (a : R k x) : Sparse k x := by
    obtain ⟨r, g, rfl, rfl⟩ := a
    obtain ⟨_, _, b⟩ := s.at_iff.mp g
    exact b.sparse
  have unique (k x y) (a : R k x) (b : R k y) : x = y := by
    obtain ⟨r, g, rfl, rfl⟩ := a
    obtain ⟨d, q, e, rfl⟩ := b
    obtain ⟨m, _, u⟩ := s.at_iff.mp g
    obtain ⟨t, _, v⟩ := s.at_iff.mp q
    rcases lt_trichotomy m t with l | rfl | l
    · exact ((v.respects u l).1 e).elim
    · rw [u.unique v]
    · exact ((u.respects v l).1 e.symm).elim
  have internal : ∃ B, ∀ k x, R k x ↔ Mem (pair k x) B := by
    let P := fun z => ∃ a, Mem a (s.history n) ∧
      ∃ r, Mem r (snd a) ∧ pair (address r) (High.field 3 r) = z
    have check : Bounded Mem (coords 1) (fun w => P (w 0)) := by
      have w := @Term.coord (Obj β) 1 0
      have a := Term.last (v := coords (α := Obj β) 1)
      have r := (Term.last (v := Bind (coords (α := Obj β) 1))).simple
      exact (Term.param (s.history n)).simple.bex ((simple_snd a.simple).bex
        ((simple_pair (simple_field 8 r) (simple_field 3 r)).eq w.lift.lift.simple))
    let p := point limit s.projectum_lt
    obtain ⟨B, b⟩ := check.separate (p := P) (productObj p p)
    refine ⟨B, fun k x => ?_⟩
    rw [b]
    constructor
    · intro a
      have c := sp k x a
      obtain ⟨r, ⟨u, m, t⟩, rfl, rfl⟩ := a
      exact ⟨productObj_iff.mpr ⟨_, _, rfl, c.1, c.2.1⟩, u, m, r, t, rfl⟩
    · rintro ⟨_, u, m, r, t, e⟩
      exact ⟨r, ⟨u, m, t⟩, Eval.pair_eq.mp e⟩
  obtain ⟨x, hx, d, absent⟩ := Regular.sparse_gap limit s.projectum_lt s.hd internal unique (by
    intro k x a
    obtain ⟨hk, hx, i, hi, j, hj, b, c⟩ := sp k x a
    exact ⟨hk, hx, i, j, hi, hj, b, c⟩) δ lt
  refine ⟨x, hx, d, ?_⟩
  rintro _ ⟨u, m, r, t, _, rfl⟩
  exact absent ⟨address r, r, ⟨u, m, t⟩, rfl, rfl⟩

end
end OrdinalRecursion.OrdinalSubset.Construction
