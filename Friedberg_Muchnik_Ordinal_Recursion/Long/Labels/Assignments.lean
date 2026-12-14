module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Decide
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Fields

namespace OrdinalRecursion.Long.Labels

@[expose] public section

open Order Ordinal ZFSet

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β} (t : Labels h l ρ)

def BlockLarge (_ : Labels h l ρ) (u : Input β) (j q x : Obj β) : Prop :=
  u.Big q u.dst (Eval.tag h 0) x (zeroObj h) (zeroObj h) (zeroObj h) j

def Target (u : Input β) (j y q x : Obj β) : Prop :=
  ρ < theta β ∧ Mem x u.opens ∧ Mem y x ∧ Mem q x ∧ t.BlockLarge u j q x

def Sent (u : Input β) (j y b q x : Obj β) : Prop :=
  u.Candidate y b q ∧ First u.bound (t.Target u j y q) x

def Routed (u : Input β) (j y b q : Obj β) : Prop :=
  ∃ x, Mem x u.bound ∧ t.Sent u j y b q x

def Internal (u : Input β) (j y b q : Obj β) : Prop :=
  ¬t.AboveKappa ∧ u.Candidate y b q ∧ ¬t.Routed u j y b q ∧
    u.Big q u.dst (Eval.tag h 3) y (zeroObj h) u.time (zeroObj h) j

def Assigned (u : Input β) (j y b q : Obj β) : Prop :=
  t.Routed u j y b q ∨ t.Internal u j y b q

def Receives (u : Input β) (j x : Obj β) : Prop :=
  ∃ y, Mem y u.bound ∧ ∃ b, Mem b u.bound ∧ ∃ q, Mem q u.bound ∧ t.Sent u j y b q x

section Tests

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {U : Γ → Input β} {Y B Q J X : Γ → Obj β}

theorem bounded_blockLarge (u : Input.SimpleFields v U) (j : Simple v J)
    (q : Simple v Q) (x : Simple v X) :
    Bounded Mem v (fun w => t.BlockLarge (U w) (J w) (Q w) (X w)) :=
  bounded_bigAt u.big q u.dst (Term.param _).simple x (Term.param _).simple
    (Term.param _).simple (Term.param _).simple j

theorem bounded_target (u : Input.SimpleFields v U) (j : Simple v J) (y : Simple v Y)
    (q : Simple v Q) (x : Simple v X) :
    Bounded Mem v (fun w => t.Target (U w) (J w) (Y w) (Q w) (X w)) :=
  (const_bounded h (ρ < theta β)).conj ((x.mem u.opens).conj
    ((y.mem x).conj ((q.mem x).conj (t.bounded_blockLarge u j q x))))

theorem bounded_sent (u : Input.SimpleFields v U) (j : Simple v J)
    (y : Simple v Y) (b : Simple v B) (q : Simple v Q) (x : Simple v X) :
    Bounded Mem v (fun w => t.Sent (U w) (J w) (Y w) (B w) (Q w) (X w)) :=
  (u.candidate y b q).conj (first_bounded u.bound x (t.bounded_target u j y q x)
    (t.bounded_target u.lift j.lift y.lift q.lift Term.last.simple))

theorem bounded_routed (u : Input.SimpleFields v U) (j : Simple v J)
    (y : Simple v Y) (b : Simple v B) (q : Simple v Q) :
    Bounded Mem v (fun w => t.Routed (U w) (J w) (Y w) (B w) (Q w)) :=
  u.bound.bex (t.bounded_sent u.lift j.lift y.lift b.lift q.lift Term.last.simple)

theorem bounded_internal (u : Input.SimpleFields v U) (j : Simple v J)
    (y : Simple v Y) (b : Simple v B) (q : Simple v Q) :
    Bounded Mem v (fun w => t.Internal (U w) (J w) (Y w) (B w) (Q w)) :=
  (const_bounded h t.AboveKappa).neg.conj ((u.candidate y b q).conj
    ((t.bounded_routed u j y b q).neg.conj
      (bounded_bigAt u.big q u.dst (Term.param _).simple y (Term.param _).simple
        u.time (Term.param _).simple j)))

theorem bounded_assigned (u : Input.SimpleFields v U) (j : Simple v J)
    (y : Simple v Y) (b : Simple v B) (q : Simple v Q) :
    Bounded Mem v (fun w => t.Assigned (U w) (J w) (Y w) (B w) (Q w)) :=
  (t.bounded_routed u j y b q).disj (t.bounded_internal u j y b q)

theorem bounded_receives (u : Input.SimpleFields v U) (j : Simple v J) (x : Simple v X) :
    Bounded Mem v (fun w => t.Receives (U w) (J w) (X w)) := by
  have y := (Term.last (v := v)).lift.lift.simple
  have b := (Term.last (v := Bind v)).lift.simple
  exact u.bound.bex (u.bound.lift.bex (u.bound.lift.lift.bex
    (t.bounded_sent u.lift.lift.lift j.lift.lift.lift y b Term.last.simple x.lift.lift.lift)))

end Tests

variable {t} {u : Input β} {j y b q x x' : Obj β}

theorem sent_unique (c : Cut (projectum β) u.bound)
    (a : t.Sent u j y b q x) (d : t.Sent u j y b q x') : x = x' :=
  a.2.unique h c d.2

theorem terminal_rule (c : Cut (projectum β) u.bound)
    (a : u.Candidate y b q) (m : Mem x u.bound) (p : t.Target u j y q x) :
    t.Assigned u j y b q := by
  obtain ⟨z, r, _⟩ := first_of_exists h c (P := t.Target u j y q) ⟨x, m, p⟩
  exact .inl ⟨z, r.1, a, r⟩

theorem internal_rule (m : ¬t.AboveKappa) (a : u.Candidate y b q)
    (p : u.Big q u.dst (Eval.tag h 3) y (zeroObj h) u.time (zeroObj h) j) :
    t.Assigned u j y b q := by
  by_cases r : t.Routed u j y b q
  · exact .inl r
  · exact .inr ⟨m, a, r, p⟩

end
end OrdinalRecursion.Long.Labels
