module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Update
public import Friedberg_Muchnik_Ordinal_Recursion.OrdinalSubset.Steps
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.OrdinalSubset

@[expose] public section

open Order Ordinal HighOrdinal
open High (field snd snd_pair fst fst_pair simple_fst simple_snd simple_field simple_matrix)
open Eval (pair)

universe u

open Balanced renaming isLimit → limit

variable {β : Ordinal.{u}} [Balanced β] {p : Predicate β} {hp : Checked p}
  {d r q H L Y k a x z : Obj β} {i : Bool} {n m t : CofinalityIndex β}

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {G Z R D K A W J : Γ → Obj β}

theorem bounded_record (r : Simple v R) :
    Bounded Mem v (fun w => Record (R w)) :=
  simple_matrix program_bounded (simple_field 0 r)
    (Eval.simple_pair (simple_field 2 r)
      (Eval.simple_pair (simple_field 9 r) (simple_field 1 r))) (simple_field 7 r)

theorem bounded_entered (i : Bool) (g : Simple v G) (x : Simple v W) :
    Bounded Mem v (fun w => Entered (G w) i (W w)) :=
  g.bex ((simple_snd Term.last.simple).bex
    ((bounded_side i Term.last.simple).conj ((simple_field 3 Term.last.simple).eq x.lift.lift)))

theorem bounded_oracle (g : Simple v G) (r : Simple v R) (x : Simple v W) (b : Bool) :
    Bounded Mem v (fun w => Entered (G w) (if b then !side (R w) else side (R w)) (W w)) := by
  let f := fun i : Bool => if b then !i else i
  apply (((bounded_side true r).conj (bounded_entered (f true) g x)).disj
    ((bounded_side false r).conj (bounded_entered (f false) g x))).congr
  intro w
  cases side (R w) <;> simp [f]

theorem bounded_clear (g : Simple v G) (r : Simple v R) :
    Bounded Mem v (fun w => Clear (G w) (R w)) :=
  (simple_field 5 r).ball (bounded_oracle g.lift r.lift Term.last.simple true).neg

theorem bounded_respects (g : Simple v G) (d : Simple v D) (r : Simple v R) :
    Bounded Mem v (fun w => Respects (G w) (D w) (R w)) :=
  (((simple_field 8 r).eq (simple_field 8 d)).neg).conj
    ((((simple_field 0 d).mem (simple_field 0 r)).implies
      ((simple_field 3 r).mem (simple_field 5 d)).neg).conj
      (((simple_field 0 d).eq (simple_field 0 r)).implies (bounded_clear g d).neg))

theorem bounded_free (g : Simple v G) (r : Simple v R) :
    Bounded Mem v (fun w => Free (G w) (R w)) :=
  (bounded_oracle g r (simple_field 3 r) false).neg.conj
    ((bounded_clear g r).conj (g.ball ((simple_snd Term.last.simple).ball
      (bounded_respects g.lift.lift Term.last.simple r.lift.lift))))

omit [Balanced β] in
theorem bounded_compute (hp : Checked p) (r : Simple v R) : Bounded Mem v
    (fun w => p ![High.field 1 (R w), High.field 3 (R w), High.field 4 (R w),
      High.field 5 (R w), High.field 6 (R w)]) := by
  apply hp.subst_simple (f := fun w =>
    ![High.field 1 (R w), High.field 3 (R w), High.field 4 (R w),
      High.field 5 (R w), High.field 6 (R w)])
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact simple_field 1 r
  · exact simple_field 3 r
  · exact simple_field 4 r
  · exact simple_field 5 r
  · exact simple_field 6 r

theorem bounded_cause (hp : Checked p) (g : Simple v G) (r : Simple v R) :
    Bounded Mem v (fun w => Cause p (G w) (R w)) := by
  have pos := (simple_field 4 r).ball (bounded_oracle g.lift r.lift Term.last.simple true)
  have t := bounded_test r
  exact (t.conj ((bounded_compute hp r).conj pos)).disj
    (t.neg.conj (((simple_field 3 r).mem (simple_field 1 r)).conj
      ((simple_field 5 r).eq (Term.param HighOrdinal.zero).simple)))

section

variable (pp : projectum β < β)
include pp

theorem bounded_point (x : Simple v W) : Bounded Mem v (fun w => Cut (projectum β) (W w)) :=
  x.mem (Term.param (point limit pp)).simple

theorem bounded_pair (a : Simple v A) (k : Simple v K) (j : Simple v J) :
    Bounded Mem v (fun w => Pairing.Reads (projectum β) (A w) (K w) (J w)) :=
  simple_matrix (p := Pairing.Reads (projectum β))
    (Pairing.bounded_reads limit pp (.coord 0) (.coord 1) (.coord 2)) a k j

theorem bounded_tag (r : Simple v R) : Bounded Mem v (fun w => Tag (R w)) := by
  have a := simple_field 8 r
  have x := simple_field 3 r
  have j := (Term.last (v := v)).lift.simple
  have s := x.bex (x.lift.bex ((bounded_pair pp j a.lift.lift a.lift.lift).conj
    (j.mem Term.last.simple)))
  exact (bounded_pair pp a (simple_field 0 r) (simple_field 11 r)).conj
    ((bounded_point pp a).conj ((bounded_point pp x).conj s))

theorem bounded_small (r : Simple v R) : Bounded Mem v (fun w => Small (R w)) := by
  have b := simple_field 10 r
  exact (bounded_point pp b).conj (((simple_field 3 r).mem b).conj ((simple_field 5 r).ball
    ((bounded_point pp Term.last.simple).implies (Term.last.simple.mem b.lift))))

theorem bounded_admitted (hp : Checked p) (g : Simple v G) (r : Simple v R) :
    Bounded Mem v (fun w => Admitted p (G w) (R w)) :=
  (bounded_record r).conj ((bounded_small pp r).conj
    ((bounded_tag pp r).conj ((bounded_free g r).conj (bounded_cause hp g r))))

end

theorem bounded_visible (l : Simple v Z) (k : Simple v K) (r : Simple v R) :
    Bounded Mem v (fun w => Visible (Z w) (K w) (R w)) :=
  (k.mem l).conj ((r.mem l).conj
    (l.bex (simple_matrix program_bounded k.lift r.lift Term.last.simple)))

omit [Balanced β] in
theorem bounded_before (k : Simple v K) (r : Simple v R) (a : Simple v A) (d : Simple v D) :
    Bounded Mem v (fun w => Before (K w) (R w) (A w) (D w)) :=
  ((simple_field 0 r).mem (simple_field 0 d)).disj
    (((simple_field 0 r).eq (simple_field 0 d)).conj (k.mem a))

theorem bounded_selected (pp : projectum β < β) (hp : Checked p)
    (l : Simple v Z) (g : Simple v G) (r : Simple v R) :
    Bounded Mem v (fun w => Selected p (Z w) (G w) (R w)) := by
  have y := (Term.last (v := v)).simple
  have a := (Term.last (v := Bind v)).lift.simple
  have z := l.lift.lift.lift
  have f := bounded_visible z a Term.last.simple
  have b := bounded_before a Term.last.simple y.lift.lift r.lift.lift.lift
  have m := bounded_admitted pp hp g.lift.lift.lift Term.last.simple
  exact (bounded_admitted pp hp g r).conj
    (l.bex ((bounded_visible l.lift y r.lift).conj
      (l.lift.ball (l.lift.lift.ball (f.implies (m.implies b.neg))))))

end
end OrdinalRecursion.OrdinalSubset
