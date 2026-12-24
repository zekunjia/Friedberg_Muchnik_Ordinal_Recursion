module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.StrictEnumeration

@[expose] public section

namespace OrdinalRecursion.Splitting.OmegaRun

open Ordinal Order ZFSet Pairing

universe u
variable {β : Ordinal.{u}}

theorem enumeration (h : IsSuccLimit β) (p : projectum β = ω) :
    ∃ E : Obj β → Obj β → Prop, StrictGraph Mem E ∧ ListsLevel ω E ∧
      TotalOn ω E ∧ ∀ x b, Cut ω b → ∃ i, E i x ∧ Mem b i :=
  enumeration_of_thresholds h
    (le_antisymm ((kappa_spec h).1.trans_eq p) (omega0_le_of_isSuccLimit (kappa_limit h)))
    (le_antisymm ((theta_le h (names h)).trans_eq p) (omega_le_theta h))

end OrdinalRecursion.Splitting.OmegaRun
