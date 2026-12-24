module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowEdgeMessages
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowEdgeOrder
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongRules

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Report.LowEdge

open High Eval Schedule LowLong LowPriority

variable {h : IsSuccLimit β} (d : Blocks h (kappa β)) (l : sigmaOneCof β < projectum β)
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {B A X Y Z : Γ → Obj β}
  {b x n r : Obj β} {V R E I : Obj β → Obj β → Prop}

noncomputable def basic : Rules h l where
  Valid := d.Valid
  pred := pred d
  Code := Edge.Code d
  Side := Edge.Side d
  key := Edge.key d
  Vote := Vote d
  Harm := Prior d
  valid_bounded := d.valid_bounded
  simple_pred := simple_pred d
  code_bounded := Edge.bounded_code d
  side_bounded := fun i {_ _ _} u => Edge.bounded_side d i u
  simple_key := Edge.simple_key d
  vote_bounded := bounded_vote d
  harm_bounded := bounded_prior d
  compare := fun _ _ => compare d
  earlier := fun _ _ _ m => ((earlier d).mp m).1
  trans := fun _ _ _ => trans d
  exclusive := Edge.exclusive d
  extra := d.box
  Turn := Turn d l
  bounded_turn := bounded_turn d l
  code_before := code_before d
  turn_unique := turn_unique d l
  cofinal := cofinal d l

theorem bounded_trigger (b : Simple v B) (x : Simple v X) (n : Simple v Y) :
    Bounded Mem v (fun w => Trigger (basic d l) (Vote d (B w)) (Error d (B w)) (X w) (Y w)) := by
  have a := (Term.last (v := v)).simple
  have t := (Term.last (v := Bind v)).simple
  have f := (bounded_vote d b.lift.lift a.lift t).implies
    (bounded_vote d x.lift.lift a.lift t)
  have g := (bounded_vote d b.lift a n.lift).implies (bounded_vote d x.lift a n.lift)
  have p := simple_pred d x
  exact (p.ball (n.lift.ball f)).conj
    ((p.ball g).neg.disj (bounded_error d b (Edge.simple_key d x) n))

theorem bounded_reported (b : Simple v B) (x : Simple v X) (w : Simple v Y) :
    Bounded Mem v (fun g =>
      Reported (basic d l) (Vote d (B g)) (Error d (B g)) (Index d (B g)) (X g) (Y g)) := by
  have n := (Term.last (v := v)).lift.simple
  have m := (Term.last (v := Bind v)).simple
  have u := Long.simple_branch ((simple_turn h l n).eq (Term.param (zeroObj h)).simple)
    (Term.param (oneObj h)).simple (Term.param (zeroObj h)).simple
  have f := w.lift.lift.eq (simple_stamp h l n m u)
  have g := bounded_trigger d l b.lift.lift x.lift.lift n
  exact (Term.param (times h l)).simple.bex ((Term.param (times h l)).simple.bex
    (f.conj ((bounded_index d b.lift.lift n m).conj g)))

def Harm (b a n : Obj β) :=
  (Mem (fst a) (fst b) ∧ Prior d b a n) ∨ (fst a = fst b ∧
    Reported (basic d l) (Vote d b) (Error d b) (Index d b) a n)

theorem bounded_harm (b : Simple v B) (x : Simple v X) (n : Simple v Y) :
    Bounded Mem v (fun w => Harm d l (B w) (X w) (Y w)) :=
  (((simple_fst x).mem (simple_fst b)).conj (bounded_prior d b x n)).disj
    (((simple_fst x).eq (simple_fst b)).conj (bounded_reported d l b x n))

noncomputable def rules : Rules h l :=
  { basic d l with Harm := Harm d l, harm_bounded := bounded_harm d l }

end Report.LowEdge
end OrdinalRecursion.Splitting
