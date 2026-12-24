module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.BalanceTables

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Balance

open Ordinal Order High Coding Visit Eval Schedule

universe u

variable {Γ : Type (u + 1)} {σ : Scope Γ (Obj height.{u})}
  {A X Y Z K I : Γ → Obj height}
  {a b r k x y z i t u v N T Q H : Obj height.{u}} {n m j : Coding.Stage.{u}}

structure Sheet where
  date : Obj height.{u}
  size : Obj height
  old : Bool → Obj height
  offers : Obj height
  errors : Obj height

def hitSide (s : Bool) (r b t : Obj height.{u}) :=
  (Predicts r true b t ∧ side b ≠ boolObj limit (!s)) ∨
  (¬Predicts r true b t ∧ side b ≠ boolObj limit s)

def agrees (P Q : Prop) := (P → Q) ∧ (Q → P)

namespace Sheet

variable (d : Sheet.{u})

def free (r : Obj height.{u}) :=
  ∀ t, Mem t time → ¬ RowAt (d.old false) r t ∧ ¬ RowAt (d.old true) r t

def first (b r a : Obj height.{u}) :=
  ∀ y, Mem y a → agrees (Predicts r true y d.date) (Predicts b true y d.date)

def avoid (s : Bool) (b r : Obj height.{u}) :=
  (∀ a, Mem a b → d.first b r a →
    ¬agrees (Predicts r true a d.date) (Predicts b true a d.date) →
      ¬hitSide s r a d.date) ∧
  (d.first b r b → ¬Predicts r true b d.date)

def safe (s : Bool) (b r t : Obj height.{u}) :=
  (Mem r b → ¬Predicts b false r t) ∧
    (Mem b r → ¬ RowAt (d.old s) r t ∧ (Live r → d.free r → ¬Mem t d.date → d.avoid s b r))

def allowed (s : Bool) (b Q : Obj height.{u}) :=
  ∀ x, Mem x Q → d.safe s b (fst x) (snd x)

def accept (s : Bool) (b : Obj height.{u}) :=
  side b = boolObj limit s ∧ ∃ Q, Mem Q (alphabet d.size) ∧
    ∃ z, Mem z d.size ∧ Mem (quintuple b (wholeRow b) Q Q z) d.offers ∧ d.allowed s b Q

def vote (b : Obj height.{u}) := d.accept false b ∨ d.accept true b

def same (r a : Obj height.{u}) := agrees (Predicts r true a d.date) (d.vote a)

def correctTo (r b : Obj height.{u}) := ∀ a, Mem a b → d.same r a

def selected (r a : Obj height.{u}) := Mem a r ∧ d.correctTo r a ∧ ¬d.same r a

def lose (s : Bool) (r : Obj height.{u}) :=
  (∃ a, Mem a r ∧ d.selected r a ∧ hitSide s r a d.date) ∨
    (s = false ∧ d.correctTo r r ∧ ∃ z, Mem z d.size ∧ RowAt d.errors r z)

def banned (s : Bool) (r t : Obj height.{u}) :=
  RowAt (d.old s) r t ∨ (Live r ∧ d.free r ∧ ¬Mem t d.date ∧ d.lose s r)

noncomputable def bans (s : Bool) : Obj height.{u} :=
  Long.select limit (block d.size) fun x => d.banned s (fst x) (snd x)

end Sheet

theorem hit_bounded (s : Bool) (r : Simple σ X) (a : Simple σ A) (t : Simple σ I) :
    Bounded Mem σ (fun w => hitSide s (X w) (A w) (I w)) :=
  let p := bounded_predicts true r a t
  (p.conj ((simple_side a).eq (Term.param _).simple).neg).disj
    (p.neg.conj ((simple_side a).eq (Term.param _).simple).neg)

theorem agrees_bounded {p q : Γ → Prop} (a : Bounded Mem σ p) (b : Bounded Mem σ q) :
    Bounded Mem σ (fun w => agrees (p w) (q w)) := (a.implies b).conj (b.implies a)

structure SimpleSheet (σ : Scope Γ (Obj height.{u})) (D : Γ → Sheet.{u}) : Prop where
  date : Simple σ (fun w => (D w).date)
  size : Simple σ (fun w => (D w).size)
  old : ∀ i, Simple σ (fun w => (D w).old i)
  offers : Simple σ (fun w => (D w).offers)
  errors : Simple σ (fun w => (D w).errors)

namespace SimpleSheet

variable {D : Γ → Sheet.{u}} (d : SimpleSheet σ D)

include d in
theorem lift : SimpleSheet (Bind σ) (fun w => D w.1) :=
  ⟨d.date.lift,d.size.lift,fun i => (d.old i).lift,d.offers.lift,d.errors.lift⟩

theorem constant (e : Sheet.{u}) : SimpleSheet σ (fun _ => e) :=
  ⟨(Term.param _).simple,(Term.param _).simple,fun _ => (Term.param _).simple,
    (Term.param _).simple,(Term.param _).simple⟩

include d

theorem free (r : Simple σ X) : Bounded Mem σ (fun w => (D w).free (X w)) :=
  (Term.param _).simple.ball ((Short.simple_row (d.old false).lift r.lift Term.last.simple).neg.conj
    (Short.simple_row (d.old true).lift r.lift Term.last.simple).neg)

theorem first (b : Simple σ Y) (r : Simple σ X) (a : Simple σ A) :
    Bounded Mem σ (fun w => (D w).first (Y w) (X w) (A w)) :=
  a.ball (agrees_bounded (bounded_predicts true r.lift Term.last.simple d.date.lift)
    (bounded_predicts true b.lift Term.last.simple d.date.lift))

theorem avoid (s : Bool) (b : Simple σ Y) (r : Simple σ X) :
    Bounded Mem σ (fun w => (D w).avoid s (Y w) (X w)) :=
  (b.ball ((d.lift.first b.lift r.lift Term.last.simple).implies
    ((agrees_bounded (bounded_predicts true r.lift Term.last.simple d.date.lift)
      (bounded_predicts true b.lift Term.last.simple d.date.lift)).neg.implies
        (hit_bounded s r.lift Term.last.simple d.date.lift).neg))).conj
    ((d.first b r b).implies (bounded_predicts true r b d.date).neg)

theorem safe (s : Bool) (b : Simple σ Y) (r : Simple σ X) (t : Simple σ I) :
    Bounded Mem σ (fun w => (D w).safe s (Y w) (X w) (I w)) :=
  ((r.mem b).implies (bounded_predicts false b r t).neg).conj
    ((b.mem r).implies ((Short.simple_row (d.old s) r t).neg.conj
      ((live_bounded r).implies ((d.free r).implies ((t.mem d.date).neg.implies (d.avoid s b r))))))

theorem accept (s : Bool) (b : Simple σ Y) : Bounded Mem σ (fun w => (D w).accept s (Y w)) := by
  have q := (Term.last (v := σ)).simple
  have z := (Term.last (v := Bind σ)).simple
  have p := simple_quintuple b.lift.lift (simple_wholeRow b.lift.lift) q.lift q.lift z
  exact ((simple_side b).eq (Term.param _).simple).conj
    ((simple_alphabet d.size).bex (d.size.lift.bex ((p.mem d.offers.lift.lift).conj
      (q.lift.ball (d.lift.lift.lift.safe s b.lift.lift.lift (simple_fst Term.last.simple)
        (simple_snd Term.last.simple))))))

theorem vote (a : Simple σ A) : Bounded Mem σ (fun w => (D w).vote (A w)) :=
  (d.accept false a).disj (d.accept true a)

theorem same (r : Simple σ X) (a : Simple σ A) :
    Bounded Mem σ (fun w => (D w).same (X w) (A w)) :=
  agrees_bounded (bounded_predicts true r a d.date) (d.vote a)

theorem correctTo (r : Simple σ X) (a : Simple σ A) :
    Bounded Mem σ (fun w => (D w).correctTo (X w) (A w)) :=
  a.ball (d.lift.same r.lift Term.last.simple)

theorem lose (s : Bool) (r : Simple σ X) : Bounded Mem σ (fun w => (D w).lose s (X w)) := by
  have a := (Term.last (v := σ)).simple
  have b : Bounded Mem σ (fun _ => s = false) := by
    apply ((Term.param (boolObj limit.{u} s)).simple.eq (Term.param (zeroObj limit)).simple).congr
    intro
    cases s
    · exact iff_of_true rfl rfl
    · exact iff_of_false (Ne.symm (zero_ne_one limit)) (by decide)
  have p := (a.mem r.lift).conj ((d.lift.correctTo r.lift a).conj (d.lift.same r.lift a).neg)
  exact (r.bex (p.conj (hit_bounded s r.lift a d.date.lift))).disj
    (b.conj ((d.correctTo r r).conj (d.size.bex (Short.simple_row d.errors.lift r.lift a))))

theorem banned (s : Bool) (r : Simple σ X) (t : Simple σ I) :
    Bounded Mem σ (fun w => (D w).banned s (X w) (I w)) :=
  (Short.simple_row (d.old s) r t).disj ((live_bounded r).conj
    ((d.free r).conj ((t.mem d.date).neg.conj (d.lose s r))))

theorem bans (s : Bool) : Simple σ (fun w => (D w).bans s) :=
  Long.simple_select limit (P := fun w x => (D w).banned s (fst x) (snd x))
    (Long.simple_product d.size (Term.param _).simple)
    (d.lift.banned s (simple_fst Term.last.simple) (simple_snd Term.last.simple))

end SimpleSheet

end OrdinalRecursion.Splitting.Friedman.Balance
