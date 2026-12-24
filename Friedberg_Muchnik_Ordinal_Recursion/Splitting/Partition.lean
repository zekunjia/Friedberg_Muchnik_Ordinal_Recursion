module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Levels

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

variable {A B : Obj β → Prop} {X : Bool → Obj β → Prop}

def SameDegree (A B : Obj β → Prop) := Strong Mem A B ∧ Strong Mem B A

def StrictlyBelow (A B : Obj β → Prop) := Strong Mem A B ∧ ¬ Strong Mem B A

structure Partition (A : Obj β → Prop) (X : Bool → Obj β → Prop) : Prop where
  native : ∀ i, Native1 Mem (X i)
  cover : ∀ x, A x ↔ X false x ∨ X true x
  disjoint : ∀ x, X false x → ¬ X true x

theorem Partition.subset (part : Partition A X) (i : Bool) {x} : X i x → A x := by
  cases i
  · exact fun m => (part.cover x).mpr (.inl m)
  · exact fun m => (part.cover x).mpr (.inr m)

theorem Partition.other (part : Partition A X) (i : Bool) {x} : A x → ¬ X i x → X (!i) x := by
  intro a n
  cases i
  · exact ((part.cover x).mp a).resolve_left n
  · exact ((part.cover x).mp a).resolve_right n

theorem Partition.excludes (part : Partition A X) (i : Bool) {x} : X i x → ¬ X (!i) x := by
  cases i
  · exact part.disjoint x
  · exact fun m f => part.disjoint x f m

end OrdinalRecursion.Splitting
