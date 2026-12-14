module

public import Friedberg_Muchnik_Ordinal_Recursion.ShortFields

@[expose] public section

namespace OrdinalRecursion.Short

open Order Ordinal Schedule High

universe u
variable {β : Ordinal.{u}} {Γ : Type (u+1)} {v : Scope Γ (Obj β)}
  {a b : Γ → Obj β} {P : Γ → Obj β → Prop}

theorem some_in (x : Simple v a)
    (p : Bounded Mem (Bind v) (fun w => P w.1 w.2)) :
    Bounded Mem v (fun w => ∃ y, Mem y (a w) ∧ P w y) := x.bex p

theorem all_in (x : Simple v a)
    (p : Bounded Mem (Bind v) (fun w => P w.1 w.2)) :
    Bounded Mem v (fun w => ∀ y, Mem y (a w) → P w y) := x.ball p

theorem native_ex (p : SigmaOne Mem (Bind v) (fun w => P w.1 w.2)) :
    SigmaOne Mem v (fun w => ∃ y, P w y) := p.ex

theorem strict_ex (p : SigmaTwo Mem (Bind v) (fun w => P w.1 w.2)) :
    SigmaTwo Mem v (fun w => ∃ y, P w y) := p.ex

theorem simple_ne (x : Simple v a) (y : Simple v b) :
    Bounded Mem v (fun w => a w ≠ b w) := (x.eq y).neg

theorem simple_row {g : Γ → Obj β} (hg : Simple v g) (ha : Simple v a) (hb : Simple v b) :
    Bounded Mem v (fun w => RowAt (g w) (a w) (b w)) :=
  ((Eval.simple_pair ha hb).mem hg).congr fun w => by
    have e : Eval.pair (a w) (b w) = orderedObj (a w) (b w) := Subtype.ext (orderedObj_val _ _).symm
    rw [e, RowAt]

theorem symm_bool {p q : Γ → Prop} (x : Bounded Mem v p) (y : Bounded Mem v q) :
    Bounded Mem v (fun w => p w ↔ q w) := Pairing.bounded_equiv x y

theorem up1 (x : Term v a) : Term (Bind (v)) (fun w => a w.1) := x.lift

theorem last1 : Term (Bind (Bind v)) (fun w => w.1.2) :=
  Term.last.lift

theorem coord1 {n : ℕ} (i : Fin n) :
    Term (Bind (coords (α := Obj β) n)) (fun w => w.1 i) :=
  (Term.coord i).lift

theorem up2 (x : Term v a) : Term (Bind (Bind (v))) (fun w => a w.1.1) := x.lift.lift

theorem last2 : Term (Bind (Bind (Bind v))) (fun w => w.1.1.2) :=
  Term.last.lift.lift

theorem coord2 {n : ℕ} (i : Fin n) :
    Term (Bind (Bind (coords (α := Obj β) n))) (fun w => w.1.1 i) :=
  (Term.coord i).lift.lift

theorem up3 (x : Term v a) : Term (Bind (Bind (Bind (v)))) (fun w => a w.1.1.1) := x.lift.lift.lift

theorem last3 : Term (Bind (Bind (Bind (Bind v)))) (fun w => w.1.1.1.2) :=
  Term.last.lift.lift.lift

theorem coord3 {n : ℕ} (i : Fin n) :
    Term (Bind (Bind (Bind (coords (α := Obj β) n)))) (fun w => w.1.1.1 i) :=
  (Term.coord i).lift.lift.lift

theorem up4 (x : Term v a) : Term (Bind (Bind (Bind (Bind (v))))) (fun w => a w.1.1.1.1) :=
  x.lift.lift.lift.lift

theorem last4 : Term (Bind (Bind (Bind (Bind (Bind v))))) (fun w => w.1.1.1.1.2) :=
  Term.last.lift.lift.lift.lift

theorem coord4 {n : ℕ} (i : Fin n) :
    Term (Bind (Bind (Bind (Bind (coords (α := Obj β) n))))) (fun w => w.1.1.1.1 i) :=
  (Term.coord i).lift.lift.lift.lift

theorem up5 (x : Term v a) : Term (Bind (Bind (Bind (Bind (Bind (v)))))) (fun w => a w.1.1.1.1.1) :=
  x.lift.lift.lift.lift.lift

theorem last5 : Term (Bind (Bind (Bind (Bind (Bind (Bind v)))))) (fun w => w.1.1.1.1.1.2) :=
  Term.last.lift.lift.lift.lift.lift

theorem coord5 {n : ℕ} (i : Fin n) :
    Term (Bind (Bind (Bind (Bind (Bind (coords (α := Obj β) n)))))) (fun w => w.1.1.1.1.1 i) :=
  (Term.coord i).lift.lift.lift.lift.lift

theorem up6 (x : Term v a) : Term (Bind (Bind (Bind (Bind (Bind (Bind (v))))))) (fun w => a w.1.1.1.1.1.1) :=
  x.lift.lift.lift.lift.lift.lift

theorem last6 : Term (Bind (Bind (Bind (Bind (Bind (Bind (Bind v))))))) (fun w => w.1.1.1.1.1.1.2) :=
  Term.last.lift.lift.lift.lift.lift.lift

theorem coord6 {n : ℕ} (i : Fin n) :
    Term (Bind (Bind (Bind (Bind (Bind (Bind (coords (α := Obj β) n))))))) (fun w => w.1.1.1.1.1.1 i) :=
  (Term.coord i).lift.lift.lift.lift.lift.lift

theorem up7 (x : Term v a) : Term (Bind (Bind (Bind (Bind (Bind (Bind (Bind (v)))))))) (fun w => a w.1.1.1.1.1.1.1) :=
  x.lift.lift.lift.lift.lift.lift.lift

theorem last7 : Term (Bind (Bind (Bind (Bind (Bind (Bind (Bind (Bind v)))))))) (fun w => w.1.1.1.1.1.1.1.2) :=
  Term.last.lift.lift.lift.lift.lift.lift.lift

theorem coord7 {n : ℕ} (i : Fin n) :
    Term (Bind (Bind (Bind (Bind (Bind (Bind (Bind (coords (α := Obj β) n)))))))) (fun w => w.1.1.1.1.1.1.1 i) :=
  (Term.coord i).lift.lift.lift.lift.lift.lift.lift

macro "fm_atom" : tactic => `(tactic|
  with_reducible first
  | assumption
  | apply Term.param
  | apply Term.coord
  | apply Term.last
  | apply up1
  | apply last1
  | apply coord1
  | apply up2
  | apply last2
  | apply coord2
  | apply up3
  | apply last3
  | apply coord3
  | apply up4
  | apply last4
  | apply coord4
  | apply up5
  | apply last5
  | apply coord5
  | apply up6
  | apply last6
  | apply coord6
  | apply up7
  | apply last7
  | apply coord7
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
  | apply symm_bool
  | apply simple_row
  | apply Simple.mem
  | apply Simple.eq)

macro "fm_bound" : tactic => `(tactic| repeat' fm_atom)

theorem packet_simple {c d e f g i : Γ → Obj β}
    (ha : Term v a) (hb : Term v b) (hc : Term v c) (hd : Term v d) (he : Term v e)
    (hf : Term v f) (hg : Term v g) (hi : Term v i) :
    Simple v (fun w => packet (a w) (b w) (c w) (d w) (e w) (f w) (g w) (i w)) := by
  unfold packet
  fm_bound

theorem all_at {c : Γ → Obj β} (ha : Term v a) (hb : Term v b) (hc : Term v c) :
    Bounded Mem v (fun w => ∀ i, Mem i (a w) → ∃ z, Mem z (b w) ∧
      RowAt (c w) i z ∧ actionRow z ≠ a w) := by
  unfold actionRow
  fm_bound

end OrdinalRecursion.Short
