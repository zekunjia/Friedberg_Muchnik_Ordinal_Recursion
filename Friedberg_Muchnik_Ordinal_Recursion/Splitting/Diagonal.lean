module

public import Friedberg_Muchnik_Ordinal_Recursion.Eval.Diagonal
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Graph
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Tag

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Eval

universe u

variable {β : Ordinal.{u}} (h : IsSuccLimit β)

/-- The section indexed by `(e,t)` consists of those `y` for which the universal
evaluator accepts `(t,y)` at code `e`. Non-pairs index the empty section. -/
def sectionAt (i y : Obj β) : Prop :=
  ∃ e t, i = pair e t ∧ SectionOfCode h e (pair t y)

def diagonal (i : Obj β) : Prop := sectionAt h i i

theorem sectionAt_pair (e t y : Obj β) :
    sectionAt h (pair e t) y ↔ SectionOfCode h e (pair t y) := by
  constructor
  · rintro ⟨a, b, eq, hy⟩
    obtain ⟨rfl, rfl⟩ := pair_eq.mp eq
    exact hy
  · exact fun hy => ⟨e, t, rfl, hy⟩

theorem sectionAt_native : Native2 Mem (sectionAt h) := by
  have i := @Term.coord (Obj β) 2 0
  have y := @Term.coord (Obj β) 2 1
  have e := Term.last (v := coords (α := Obj β) 2)
  have t := Term.last (v := Bind (coords (α := Obj β) 2))
  have index := i.lift.lift.simple.eq (simple_pair e.lift.simple t.simple)
  have arg := Term.last.simple.eq (simple_pair t.lift.simple y.lift.lift.lift.simple)
  have app := (FixedPoint.native h (universalTable_spec h)).apply e.lift.lift .last
  exact ((SigmaOne.matrix index).conj ((SigmaOne.matrix arg).conj app).ex).ex.ex.congr
    (by intro w; simp [sectionAt, SectionOfCode])

theorem sectionAt_codes {R : Obj β → Obj β → Prop} (n : Native2 Mem R) :
    ∃ k, ∀ t y, R t y ↔ sectionAt h (pair k t) y := by
  obtain ⟨k, code⟩ := (FixedPoint.universal h (universalTable_spec h) _).mp n.pack_pairs
  refine ⟨k, fun t y => ?_⟩
  rw [sectionAt_pair, SectionOfCode, code]
  constructor
  · exact fun r => ⟨t, y, rfl, r⟩
  · rintro ⟨a, b, eq, r⟩
    obtain ⟨rfl, rfl⟩ := pair_eq.mp eq
    exact r

theorem diagonal_native : Native1 Mem (diagonal h) :=
  (sectionAt_native h).apply (.coord 0) (.coord 0)

theorem diagonal_tag {X : Obj β → Prop} (n : Native1 Mem X) :
    ∃ k, ∀ x, X x ↔ diagonal h (pair k x) := by
  have r : Native2 Mem (fun t _ => X t) := n.apply (.coord 0)
  obtain ⟨k, code⟩ := sectionAt_codes h r
  exact ⟨k, fun x => code x (pair k x)⟩

theorem diagonal_nonrecursive : ¬ Native1 Mem (fun x => ¬ diagonal h x) := by
  intro n
  have r : Native2 Mem (fun _ y => ¬ diagonal h y) := n.apply (.coord 1)
  obtain ⟨k, code⟩ := sectionAt_codes h r
  exact iff_not_self (code (ops h).empty (pair k (ops h).empty)).symm

theorem diagonal_complete {X : Obj β → Prop} (n : Native1 Mem X) :
    Strong Mem X (diagonal h) := by
  obtain ⟨k, code⟩ := diagonal_tag h n
  exact strong_of_tag h k code

end OrdinalRecursion.Splitting
