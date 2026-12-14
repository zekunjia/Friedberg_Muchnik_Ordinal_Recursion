module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Assignments
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.EventCodes

namespace OrdinalRecursion.Long.Labels

@[expose] public section

open Order Ordinal ZFSet Decision

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β} (t : Labels h l ρ)

def Agrees (u : Input β) (y b F : Obj β) : Prop :=
  ∀ a, Mem a b →
    (∀ m, Mem m u.time → (Mem (t.bitAt m a) (t.reportAt y b u.src) ↔ u.WasBit m y a)) ∧
    (Mem (t.bitAt u.time a) (t.reportAt y b u.src) ↔ ∃ q, Mem q u.bound ∧ RowAt F a q)

def Fits (u : Input β) (j y b q : Obj β) : Prop :=
  u.Eligible y b q ∧ (t.AboveKappa →
    ¬u.Big q u.dst (Eval.tag h 2) y b u.time (zeroObj h) j)

def Allowed (u : Input β) (y b F : Obj β) : Prop :=
  (t.AboveKappa ∧ t.Agrees u y b F) ∨
    (¬t.AboveKappa ∧ ∀ a, Mem a b → ∀ q, Mem q u.bound → ¬u.Eligible y a q)

def InnerRule (u : Input β) (j y b F q : Obj β) : Prop :=
  t.Allowed u y b F ∧ First u.bound (t.Fits u j y b) q

noncomputable def innerTable (u : Input β) (j y : Obj β) : Obj β :=
  solve h l u.bound (t.InnerRule u j y)

def Blocked (u : Input β) (y F : Obj β) : Prop :=
  ρ < theta β ∧ ∃ x, Mem x y ∧ ∃ q, Mem q u.bound ∧
    RowAt F x q ∧ t.BlockLarge u u.level q y

def Active (u : Input β) (y F : Obj β) : Prop :=
  Mem y u.opens ∧ (t.AboveKappa → ¬t.Blocked u y F)

def OuterRule (u : Input β) (j y F q : Obj β) : Prop :=
  t.Active u y F ∧ ∃ b, Mem b u.bound ∧ RowAt (t.innerTable u j y) b q

noncomputable def outerTable (u : Input β) (j : Obj β) : Obj β :=
  solve h l u.bound (t.OuterRule u j)

def Chosen (u : Input β) (j y b q : Obj β) : Prop :=
  Mem y u.bound ∧ t.Active u y (t.outerTable u j) ∧ RowAt (t.innerTable u j y) b q

def ToHit (u : Input β) (j y b q : Obj β) : Prop :=
  Mem y u.bound ∧ Mem b u.bound ∧ Mem q u.bound ∧
    t.Active u y (t.outerTable u j) ∧ t.AboveKappa ∧
    t.Agrees u y b (t.innerTable u j y) ∧ u.Eligible y b q ∧
    ¬∃ k, Mem k u.bound ∧ RowAt (t.innerTable u j y) b k

def Closed (u : Input β) (j y : Obj β) : Prop :=
  t.Receives u j y ∨ (Mem y u.opens ∧ t.Blocked u y (t.outerTable u j))

section Tests
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {U : Γ → Input β} {Y B Q J F : Γ → Obj β}

theorem bounded_agrees (u : Input.SimpleFields v U) (y : Simple v Y) (b : Simple v B)
    (f : Simple v F) : Bounded Mem v (fun w => t.Agrees (U w) (Y w) (B w) (F w)) := by
  have a := (Term.last (v := v)).simple
  have r := t.simple_reportAt y b u.src
  have m := (t.simple_bitAt Term.last.simple a.lift).mem r.lift.lift
  have s := (t.simple_bitAt u.time.lift a).mem r.lift
  exact b.ball ((u.time.lift.ball (Pairing.bounded_equiv m
    (u.lift.lift.was_bit Term.last.simple y.lift.lift a.lift))).conj
      (Pairing.bounded_equiv s (u.bound.lift.bex (Short.simple_row f.lift.lift
        a.lift Term.last.simple))))

theorem bounded_fits (u : Input.SimpleFields v U) (j : Simple v J)
    (y : Simple v Y) (b : Simple v B) (q : Simple v Q) :
    Bounded Mem v (fun w => t.Fits (U w) (J w) (Y w) (B w) (Q w)) :=
  (u.eligible y b q).conj ((const_bounded h t.AboveKappa).implies
    (bounded_bigAt u.big q u.dst (Term.param _).simple y b u.time (Term.param _).simple j).neg)

theorem bounded_allowed (u : Input.SimpleFields v U) (y : Simple v Y)
    (b : Simple v B) (f : Simple v F) :
    Bounded Mem v (fun w => t.Allowed (U w) (Y w) (B w) (F w)) :=
  ((const_bounded h t.AboveKappa).conj (t.bounded_agrees u y b f)).disj
    ((const_bounded h t.AboveKappa).neg.conj (b.ball (u.bound.lift.ball
      (u.lift.lift.eligible y.lift.lift (Term.last (v := v)).lift.simple Term.last.simple).neg)))

theorem bounded_innerRule (u : Input.SimpleFields v U) (j : Simple v J) (y : Simple v Y)
    (b : Simple v B) (f : Simple v F) (q : Simple v Q) :
    Bounded Mem v (fun w => t.InnerRule (U w) (J w) (Y w) (B w) (F w) (Q w)) :=
  (t.bounded_allowed u y b f).conj
    (first_bounded u.bound q (t.bounded_fits u j y b q)
      (t.bounded_fits u.lift j.lift y.lift b.lift Term.last.simple))

theorem simple_innerTable (u : Input.SimpleFields v U) (j : Simple v J) (y : Simple v Y) :
    Simple v (fun w => t.innerTable (U w) (J w) (Y w)) := by
  have b := (Term.last (v := Bind v)).lift.simple
  have f := (Term.last (v := v)).lift.lift.simple
  exact simple_solve h l u.bound (A := fun w => t.InnerRule (U w) (J w) (Y w))
    (t.bounded_innerRule u.lift.lift.lift j.lift.lift.lift y.lift.lift.lift b
      (simple_cut b f) Term.last.simple)

theorem bounded_blocked (u : Input.SimpleFields v U) (y : Simple v Y) (f : Simple v F) :
    Bounded Mem v (fun w => t.Blocked (U w) (Y w) (F w)) :=
  (const_bounded h (ρ < theta β)).conj (y.bex (u.bound.lift.bex
    ((Short.simple_row f.lift.lift (Term.last (v := v)).lift.simple Term.last.simple).conj
      (t.bounded_blockLarge u.lift.lift u.level.lift.lift Term.last.simple y.lift.lift))))

theorem bounded_active (u : Input.SimpleFields v U) (y : Simple v Y) (f : Simple v F) :
    Bounded Mem v (fun w => t.Active (U w) (Y w) (F w)) :=
  (y.mem u.opens).conj ((const_bounded h t.AboveKappa).implies (t.bounded_blocked u y f).neg)

theorem bounded_outerRule (u : Input.SimpleFields v U) (j : Simple v J)
    (y : Simple v Y) (f : Simple v F) (q : Simple v Q) :
    Bounded Mem v (fun w => t.OuterRule (U w) (J w) (Y w) (F w) (Q w)) :=
  (t.bounded_active u y f).conj (u.bound.bex
    (Short.simple_row (t.simple_innerTable u j y).lift Term.last.simple q.lift))

theorem simple_outerTable (u : Input.SimpleFields v U) (j : Simple v J) :
    Simple v (fun w => t.outerTable (U w) (J w)) := by
  have y := (Term.last (v := Bind v)).lift.simple
  have f := (Term.last (v := v)).lift.lift.simple
  exact simple_solve h l u.bound (A := fun w => t.OuterRule (U w) (J w))
    (t.bounded_outerRule u.lift.lift.lift j.lift.lift.lift y (simple_cut y f) Term.last.simple)

theorem bounded_chosen (u : Input.SimpleFields v U) (j : Simple v J)
    (y : Simple v Y) (b : Simple v B) (q : Simple v Q) :
    Bounded Mem v (fun w => t.Chosen (U w) (J w) (Y w) (B w) (Q w)) :=
  (y.mem u.bound).conj ((t.bounded_active u y (t.simple_outerTable u j)).conj
    (Short.simple_row (t.simple_innerTable u j y) b q))

theorem bounded_toHit (u : Input.SimpleFields v U) (j : Simple v J)
    (y : Simple v Y) (b : Simple v B) (q : Simple v Q) :
    Bounded Mem v (fun w => t.ToHit (U w) (J w) (Y w) (B w) (Q w)) := by
  have f := t.simple_innerTable u j y
  have r := (u.bound.bex (Short.simple_row f.lift b.lift Term.last.simple)).neg
  have e := (t.bounded_agrees u y b f).conj ((u.eligible y b q).conj r)
  have a := t.bounded_active u y (t.simple_outerTable u j)
  exact (y.mem u.bound).conj ((b.mem u.bound).conj ((q.mem u.bound).conj
    (a.conj ((const_bounded h t.AboveKappa).conj e))))

theorem bounded_closed (u : Input.SimpleFields v U) (j : Simple v J) (y : Simple v Y) :
    Bounded Mem v (fun w => t.Closed (U w) (J w) (Y w)) :=
  (t.bounded_receives u j y).disj ((y.mem u.opens).conj
    (t.bounded_blocked u y (t.simple_outerTable u j)))

end Tests
end
end OrdinalRecursion.Long.Labels
