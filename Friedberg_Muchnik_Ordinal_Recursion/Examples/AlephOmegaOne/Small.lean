module

public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephHeight.Bounds
public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmegaOne.Base
public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Carrier
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.NativeTrace

namespace OrdinalRecursion.AlephOmegaOne

@[expose] public section

open Order Ordinal Cardinal ZFSet

universe u

def Constructible : Prop :=
  ∀ X : ZFSet.{u}, ∃ β : Ordinal.{u}, X ∈ S β

variable {a : Cardinal.{u}} {μ γ : Ordinal.{u}} {X : ZFSet.{u}}

theorem small_at_card (v : Constructible.{u}) (m : IsSuccLimit μ)
    (lt : μ < a.ord) (sub : X ⊆ S μ) : X ∈ S a.ord := by
  obtain ⟨η, hx⟩ := v X
  let β := max η a.ord + ω
  have h : IsSuccLimit β := isSuccLimit_add _ isSuccLimit_omega0
  have l : a.ord < β := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ omega0_pos)
  have k : η ≤ β := (le_max_left _ _).trans (lt_add_of_pos_right _ omega0_pos).le
  exact reflect_subset_of_le_projectum h (uniformization h)
    (AlephHeight.ord_mCardinal h l) (AlephHeight.ord_le_projectum h l.le) m lt
    (S_mono k hx) sub

theorem small (v : Constructible.{u}) (m : IsSuccLimit μ)
    (lt : μ < top) (sub : X ⊆ S μ) : X ∈ S top :=
  small_at_card v m lt sub

theorem cut_limit (γ : Ordinal.{u}) : IsSuccLimit (cut γ) :=
  isSuccLimit_ord (aleph0_le_aleph γ)

theorem trace_small (v : Constructible.{u}) (sub : X ⊆ (cut γ).toZFSet) :
    X ∈ S (cut (succ γ)) := by
  apply small_at_card v (cut_limit γ) (cut_lt_cut.mpr (lt_succ γ))
  intro x hx
  obtain ⟨k, hk, rfl⟩ := mem_toZFSet_iff.mp (sub hx)
  exact (toZFSet_mem_S (cut_limit γ)).mpr hk

end
end OrdinalRecursion.AlephOmegaOne
