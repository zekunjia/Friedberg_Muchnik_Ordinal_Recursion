module

public import Friedberg_Muchnik_Ordinal_Recursion.Reducibility.Reductions
public import Friedberg_Muchnik_Ordinal_Recursion.Reducibility.Variants

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β}

def Normalized (h : IsSuccLimit β) (A : Bool → Obj β → Prop) : Prop :=
  ∀ i, Native1 Mem (A i) ∧ (∀ x, A i x → Cut (projectum β) x) ∧
    A i (zeroObj h) ∧ ¬ A i (oneObj h)

def DisagreementAt (h : IsSuccLimit β) (U : ObjRel5 β) : Prop :=
  ∃ A, Normalized h A ∧ Disagreements Mem U (ops h).empty (FullSupport (projectum β)) A

theorem DisagreementAt.incomparable {U : ObjRel5 β} (b : DisagreementAt h U)
    (enum : Enumerates Mem U) : IncomparableAt β := by
  obtain ⟨A, norm, diff⟩ := b
  exact ⟨A, fun i => (norm i).1, diff.not_strong (ops h).empty_spec enum⟩

end OrdinalRecursion
