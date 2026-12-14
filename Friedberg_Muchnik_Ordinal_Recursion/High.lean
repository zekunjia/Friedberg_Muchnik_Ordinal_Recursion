module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal

@[expose] public section

namespace OrdinalRecursion

open Ordinal

universe u
variable {β : Ordinal.{u}}

theorem no_negative_tests_small (h : Order.IsSuccLimit β) (hc : c β = ω)
    (hp : projectum β = ω) :
    ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      ∀ i, ¬ Test Mem (fun x => ¬ A i x) (A (!i)) :=
  no_negative_tests_high h (hp.trans hc.symm).le

theorem incomparable_small (h : Order.IsSuccLimit β) (hc : c β = ω)
    (hp : projectum β = ω) : IncomparableAt β := by
  obtain ⟨A, a, g⟩ := no_negative_tests_small h hc hp
  exact ⟨A, a, fun i E => g i (E.weak (ops h)).2⟩

theorem no_negative_tests_omega :
    ∃ A : Bool → Obj (ω : Ordinal.{u}) → Prop, (∀ i, Native1 Mem (A i)) ∧
      ∀ i, ¬ Test Mem (fun x => ¬ A i x) (A (!i)) :=
  no_negative_tests_small isSuccLimit_omega0
    (le_antisymm (c_le isSuccLimit_omega0)
      (omega0_le_of_isSuccLimit (c_limit isSuccLimit_omega0)))
    (le_antisymm (projectum_le isSuccLimit_omega0)
      (omega0_le_of_isSuccLimit (projectum_limit isSuccLimit_omega0)))

theorem incomparable_omega : IncomparableAt (ω : Ordinal.{u}) := by
  obtain ⟨A, h, g⟩ := no_negative_tests_omega.{u}
  exact ⟨A, h, fun i E => g i (E.weak (ops isSuccLimit_omega0)).2⟩

end OrdinalRecursion

end
