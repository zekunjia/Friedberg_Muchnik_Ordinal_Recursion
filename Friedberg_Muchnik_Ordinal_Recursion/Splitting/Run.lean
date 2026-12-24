module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Partition
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Supports

@[expose] public section

namespace OrdinalRecursion.Splitting.Avoid

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

abbrev Records (β : Ordinal.{u}) :=
  Bool → Obj β → Obj β → Obj β → Obj β → Obj β → Prop

def Earlier (j : Bool) (v : Obj β) (i : Bool) (u : Obj β) :=
  Mem v u ∨ (v = u ∧ j = false ∧ i = true)

def At (r : Records β) (i : Bool) (u s : Obj β) := ∃ e N V, r i u e s N V

def Length (r : Records β) (i : Bool) (u e s l : Obj β) :=
  ∀ x, Mem x l ↔ ∃ t, Mem t s ∧ (Mem x t ∨ x = t) ∧ ∃ N V, r i u e t N V

def Suspended (r : Records β) (b : Obj β → Obj β) (y : Bool → Obj β → Obj β)
    (i : Bool) (u e s : Obj β) :=
  ∃ t N V, Mem t s ∧ r i u e t N V ∧ (∃ x, Mem x N ∧ Mem x (b s)) ∧
    ∀ x, Mem x V → ¬ Mem x (y i s)

def Request (h : IsSuccLimit β) (r : Records β) (b : Obj β → Obj β)
    (i : Bool) (u e s N : Obj β) :=
  ∃ (l : Ordinal) (a : l < β), Length r i u e s (point h a) ∧ N = remove (fine h a) (b s)

structure Approx (A : Obj β → Prop) (a : Obj β → Obj β) : Prop where
  native : Native2 Mem (fun s U => Cut β s ∧ a s = U)
  mono : ∀ s t, Cut β t → Mem s t → Included (a s) (a t)
  cover : ∀ x, A x ↔ ∃ s, Cut β s ∧ Mem x (a s)

structure Run (h : IsSuccLimit β) (μ : Ordinal.{u}) (R : ObjRel3 β)
    (A B : Obj β → Prop) (X : Bool → Obj β → Prop) (r : Records β)
    (b : Obj β → Obj β) (y : Bool → Obj β → Obj β) : Prop where
  part : Partition A X
  target : Approx B b
  side : ∀ i, Approx (X i) (y i)
  native : ∀ i, Native5 Mem (r i)
  idle : Native1 Mem (fun s => Cut β s ∧ ∀ i u, ¬ At r i u s)
  unique : ∀ i u e s N V j v k M W, r i u e s N V → r j v k s M W →
    i = j ∧ u = v ∧ e = k ∧ N = M ∧ V = W
  action : ∀ i u e s N V, r i u e s N V →
    Cut β s ∧ Cut μ u ∧ (∃ Q, R u s Q ∧ Mem e Q) ∧
    Request h r b i u e s N ∧ SectionOfCode h e (Eval.pair N V) ∧
    (∀ x, Mem x V → ¬ Mem x (y i s)) ∧ ¬ Suspended r b y i u e s
  injury : ∀ i u e z N V, r i u e z N V → ∀ s, (z = s ∨ Mem z s) →
    (∀ x, Mem x V → ¬ Mem x (y i s)) → ∀ t, Cut β t → Mem s t →
    (∃ x, Mem x V ∧ Mem x (y i t)) →
    ∃ j v k a M W x, Earlier j v i u ∧ r j v k a M W ∧ Mem x W ∧ A x ∧
      ¬ Mem x (y false s) ∧ ¬ Mem x (y true s)
  progress : ∀ i u e N V, Cut μ u → SectionOfCode h e (Eval.pair N V) →
    ∃ a < β, ∀ s, Cut β s → ¬ Cut a s → (∃ Q, R u s Q ∧ Mem e Q) →
      Request h r b i u e s N → (∀ x, Mem x V → ¬ Mem x (y i s)) →
      ¬ Suspended r b y i u e s → At r i u s ∨ ∃ j v, Earlier j v i u ∧ At r j v s

end OrdinalRecursion.Splitting.Avoid
