module

public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmega.Enumeration

namespace OrdinalRecursion.AlephOmega

@[expose] public section

open Ordinal Order

universe u

noncomputable def height : Ordinal.{u} := alpha * ω

theorem limit : IsSuccLimit height.{u} := AlephHeight.Blocks.limit omega_lt_alpha.le

theorem proper : alpha < height.{u} := AlephHeight.Blocks.proper omega_lt_alpha.le

theorem projectum_eq : projectum height.{u} = alpha := alpha_card.projectum_eq omega_lt_alpha.le

theorem sigmaOneCof_eq : sigmaOneCof height.{u} = ω :=
  AlephHeight.Blocks.sigmaOneCof_eq omega_lt_alpha.le

theorem projectumCof_eq : projectumCof height.{u} = ω := by
  rw [projectumCof, projectum_eq]
  exact recCof_eq limit proper

theorem cof_below : CofBelow height.{u} := by
  rw [CofBelow, sigmaOneCof_eq, projectumCof_eq, projectum_eq]
  exact ⟨omega_lt_alpha, omega_lt_alpha⟩

theorem exists_cof_below : ∃ β : Ordinal.{u}, IsSuccLimit β ∧ CofBelow β :=
  ⟨height, limit, cof_below⟩

end
end OrdinalRecursion.AlephOmega
