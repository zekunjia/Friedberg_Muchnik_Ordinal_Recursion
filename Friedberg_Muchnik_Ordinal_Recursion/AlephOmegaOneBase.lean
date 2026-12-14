module

public import Mathlib.SetTheory.Cardinal.Regular

namespace OrdinalRecursion.AlephOmegaOne

@[expose] public section

open Order Ordinal Cardinal

universe u

noncomputable abbrev cut (γ : Ordinal.{u}) : Ordinal.{u} := (aleph γ).ord

noncomputable abbrev top : Ordinal.{u} := cut ω₁

theorem cut_eq (γ : Ordinal.{u}) : cut γ = omega γ := ord_aleph γ

theorem cut_lt_cut {γ δ : Ordinal.{u}} : cut γ < cut δ ↔ γ < δ := by
  rw [cut_eq, cut_eq, omega_lt_omega]

theorem cut_le_cut {γ δ : Ordinal.{u}} : cut γ ≤ cut δ ↔ γ ≤ δ := by
  rw [cut_eq, cut_eq, omega_le_omega]

theorem cut_lt_top {γ : Ordinal.{u}} : cut γ < top ↔ γ < ω₁ := cut_lt_cut

theorem omega_one_lt_top : (ω₁ : Ordinal.{u}) < top := by
  rw [show (ω₁ : Ordinal.{u}) = cut 1 from (cut_eq 1).symm, cut_lt_top]
  exact one_lt_omega0.trans omega0_lt_omega_one

theorem omega_one_limit : IsSuccLimit (ω₁ : Ordinal.{u}) := by
  rw [← ord_aleph]
  exact isSuccLimit_ord (aleph0_le_aleph _)

theorem top_limit : IsSuccLimit top.{u} := isSuccLimit_ord (aleph0_le_aleph _)

theorem cut_cofinal {t : Ordinal.{u}} (h : t < top) : ∃ γ < ω₁, t < cut γ := by
  change t < cut ω₁ at h
  rw [cut_eq] at h
  obtain ⟨γ, hγ, r⟩ := (isNormal_omega.lt_iff_exists_lt omega_one_limit).mp h
  exact ⟨γ, hγ, r.trans_eq (cut_eq _).symm⟩

end
end OrdinalRecursion.AlephOmegaOne
