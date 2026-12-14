module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Fields

@[expose] public section

namespace OrdinalRecursion.Short

open Order Ordinal Schedule High

universe u
variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {a b : Γ → Obj β} {P : Γ → Obj β → Prop}

theorem some_in (x : Simple v a)
    (p : Bounded Mem (Bind v) (fun w => P w.1 w.2)) :
    Bounded Mem v (fun w => ∃ y, Mem y (a w) ∧ P w y) := x.bex p

theorem all_in (x : Simple v a)
    (p : Bounded Mem (Bind v) (fun w => P w.1 w.2)) :
    Bounded Mem v (fun w => ∀ y, Mem y (a w) → P w y) := x.ball p

theorem strict_ex (p : SigmaTwo Mem (Bind v) (fun w => P w.1 w.2)) :
    SigmaTwo Mem v (fun w => ∃ y, P w y) := p.ex

theorem simple_ne (x : Simple v a) (y : Simple v b) :
    Bounded Mem v (fun w => a w ≠ b w) := (x.eq y).neg

theorem simple_row {g : Γ → Obj β} (hg : Simple v g) (ha : Simple v a) (hb : Simple v b) :
    Bounded Mem v (fun w => RowAt (g w) (a w) (b w)) :=
  (Eval.simple_pair ha hb).mem hg

theorem up1 (x : Term v a) : Term (Bind (v)) (fun w => a w.1) := x.lift

theorem up2 (x : Term v a) : Term (Bind (Bind (v))) (fun w => a w.1.1) := x.lift.lift

/-- Apply one formation rule for a term or bounded formula, or use a hypothesis. -/
macro (name := fmAtom) "fm_atom" : tactic => `(tactic|
  with_reducible first
  | assumption
  | apply Term.param
  | apply Term.coord
  | apply Term.last
  | apply up1
  | apply up2
  | apply simple_fst
  | apply simple_snd
  | apply Eval.simple_pair
  | apply Term.simple
  | apply some_in
  | apply all_in
  | apply Bounded.conj
  | apply Bounded.disj
  | apply Bounded.neg
  | apply simple_ne
  | apply Bounded.implies
  | apply simple_row
  | apply Simple.mem
  | apply Simple.eq)

/-- Apply `fm_atom` repeatedly to the resulting subgoals. -/
macro (name := fmBound) "fm_bound" : tactic => `(tactic| repeat' fm_atom)

theorem packet_simple {c d e f g i : Γ → Obj β}
    (ha : Term v a) (hb : Term v b) (hc : Term v c) (hd : Term v d) (he : Term v e)
    (hf : Term v f) (hg : Term v g) (hi : Term v i) :
    Simple v (fun w => packet (a w) (b w) (c w) (d w) (e w) (f w) (g w) (i w)) := by
  unfold packet
  fm_bound

end OrdinalRecursion.Short
