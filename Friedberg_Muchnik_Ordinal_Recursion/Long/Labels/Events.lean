module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Decisions
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Hit

namespace OrdinalRecursion.Long.Labels

@[expose] public section

open Order Ordinal ZFSet

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β} (t : Labels h l ρ)

def Declared (u : Input β) (j k y b q x : Obj β) : Prop :=
  Mem y u.bound ∧ Mem b u.bound ∧ Mem q u.bound ∧ Mem x u.bound ∧
    ((k = Eval.tag h 0 ∧ t.Sent u j y b q x) ∨
      x = y ∧ ((k = Eval.tag h 1 ∧ t.AboveKappa ∧ t.Chosen u j y b q) ∨
        (k = Eval.tag h 2 ∧ t.ToHit u j y b q) ∨
        (k = Eval.tag h 3 ∧ t.Internal u j y b q) ∨
        (k = Eval.tag h 4 ∧ ¬t.AboveKappa ∧ t.Chosen u j y b q)))

def Finishes (_ : Labels h l ρ) (k : Obj β) : Prop :=
  k = Eval.tag h 1 ∨ k = Eval.tag h 4

noncomputable def eventSide (u : Input β) (k : Obj β) : Obj β :=
  branch (t.Finishes k) u.src u.dst

noncomputable def eventBirth (u : Input β) (k y b : Obj β) : Obj β :=
  branch (k = Eval.tag h 4) (t.birth u y b) (zeroObj h)

noncomputable def area (u : Input β) (k y b x : Obj β) : Obj β :=
  t.region k x b u.time (t.eventBirth u k y b) (t.eventSide u k)

noncomputable def defaultSet (u : Input β) (k y b x : Obj β) : Obj β :=
  branch (k = Eval.tag h 4)
    (column h l x b (t.birth u y b) (t.col u (t.birth u y b))) (t.area u k y b x)

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {U : Γ → Input β}
    {J K Y B Q X : Γ → Obj β}

theorem bounded_declared (u : Input.SimpleFields v U) (j : Simple v J)
    (k : Simple v K) (y : Simple v Y) (b : Simple v B) (q : Simple v Q) (x : Simple v X) :
    Bounded Mem v (fun w => t.Declared (U w) (J w) (K w) (Y w) (B w) (Q w) (X w)) := by
  have c := t.bounded_chosen u j y b q
  have m := const_bounded (v := v) h t.AboveKappa
  have tag := fun n => k.eq (Term.param (Eval.tag h n)).simple
  exact (y.mem u.bound).conj ((b.mem u.bound).conj ((q.mem u.bound).conj ((x.mem u.bound).conj
    (((tag 0).conj (t.bounded_sent u j y b q x)).disj
      ((x.eq y).conj (((tag 1).conj (m.conj c)).disj
        (((tag 2).conj (t.bounded_toHit u j y b q)).disj
          (((tag 3).conj (t.bounded_internal u j y b q)).disj ((tag 4).conj (m.neg.conj c))))))))))

theorem bounded_finishes (k : Simple v K) :
    Bounded Mem v (fun w => t.Finishes (K w)) :=
  (k.eq (Term.param _).simple).disj (k.eq (Term.param _).simple)

theorem simple_eventSide (u : Input.SimpleFields v U) (k : Simple v K) :
    Simple v (fun w => t.eventSide (U w) (K w)) :=
  simple_branch (t.bounded_finishes k) u.src u.dst

theorem simple_eventBirth (u : Input.SimpleFields v U)
    (k : Simple v K) (y : Simple v Y) (b : Simple v B) :
    Simple v (fun w => t.eventBirth (U w) (K w) (Y w) (B w)) :=
  simple_branch (k.eq (Term.param _).simple) (t.simple_birth u y b) (Term.param _).simple

theorem simple_area (u : Input.SimpleFields v U) (k : Simple v K)
    (y : Simple v Y) (b : Simple v B) (x : Simple v X) :
    Simple v (fun w => t.area (U w) (K w) (Y w) (B w) (X w)) :=
  t.simple_region k x b u.time (t.simple_eventBirth u k y b) (t.simple_eventSide u k)

theorem simple_defaultSet (u : Input.SimpleFields v U) (k : Simple v K)
    (y : Simple v Y) (b : Simple v B) (x : Simple v X) :
    Simple v (fun w => t.defaultSet (U w) (K w) (Y w) (B w) (X w)) :=
  simple_branch (k.eq (Term.param _).simple)
    (simple_column h l x b (t.simple_birth u y b) (t.simple_col u (t.simple_birth u y b)))
    (t.simple_area u k y b x)

theorem default_domain {u : Input β} {k y b x a : Obj β} (g : Mem a (t.defaultSet u k y b x)) :
    Addresses.Domain h (projectum β) a := by
  unfold defaultSet branch at g
  split at g
  · exact ((mem_column h l).mp g).domain
  · exact t.region_domain g

end
end OrdinalRecursion.Long.Labels
