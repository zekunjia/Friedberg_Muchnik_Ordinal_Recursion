module

public import Friedberg_Muchnik_Ordinal_Recursion.AlephHeight
public import Friedberg_Muchnik_Ordinal_Recursion.PairCarrierCollapse
public import Friedberg_Muchnik_Ordinal_Recursion.NativeTrace

namespace OrdinalRecursion.AlephOmega

@[expose] public section

open Ordinal Order Cardinal ZFSet

universe u

variable {β γ ρ μ δ : Ordinal.{u}} {a : Cardinal.{u}}

def LCardinal (ρ : Ordinal.{u}) : Prop :=
  ∀ β, IsSuccLimit β → ρ < β → MCardinal β ρ

theorem external (a : Cardinal.{u}) : LCardinal a.ord :=
  fun _ h lt => AlephHeight.ord_mCardinal h lt

theorem omega_card : LCardinal (ω : Ordinal.{u}) := by
  rw [← Cardinal.ord_aleph0]
  exact external _

theorem above (ρ : Ordinal.{u}) : ∃ μ, ρ < μ ∧ LCardinal μ :=
  ⟨_, lt_ord_succ_card ρ, external _⟩

theorem LCardinal.limit (r : LCardinal ρ) (w : ω ≤ ρ) : IsSuccLimit ρ :=
  have h := isSuccLimit_add ρ isSuccLimit_omega0
  (r _ h (lt_add_of_pos_right _ omega0_pos)).isSuccLimit h w

theorem raised_internal (h : IsSuccLimit β) (l : IsSuccLimit γ) (lt : γ < β)
    {f : Ordinal.{u} → Ordinal.{u}} (n : NativeMap γ δ μ f) :
    InternalMap β δ μ f := by
  apply InternalMap.of_bounded h (n.dom.trans_lt lt) (n.cod.trans_lt lt) n.maps
  intro Γ v x y hx hy
  apply (n.native.bounded_raised h l lt hx hy).congr
  intro w
  constructor
  · rintro ⟨a, b, ax, by', i, hi, ia, fb⟩
    exact ⟨i, hi, ia.trans ax, fb.trans by'⟩
  · rintro ⟨i, hi, ix, fy⟩
    exact ⟨point l (hi.trans_le n.dom), point l ((n.maps i hi).trans_le n.cod), ix, fy, i, hi, rfl, rfl⟩

theorem LCardinal.le_projectum (r : LCardinal ρ) (h : IsSuccLimit β) (le : ρ ≤ β) :
    ρ ≤ projectum β := by
  apply le_of_not_gt
  intro hp
  have l := isSuccLimit_add β isSuccLimit_omega0
  have b : β < β + ω := lt_add_of_pos_right _ omega0_pos
  obtain ⟨f, n, i⟩ := projectum_spec h
  exact (r _ l (le.trans_lt b)).2 _ hp
    ⟨f, raised_internal l h b (n.restrict h le), i.mono (Set.Iio_subset_Iio le)⟩

theorem LCardinal.projectum_eq (r : LCardinal ρ) (w : ω ≤ ρ) :
    projectum (ρ * ω) = ρ := by
  have l := AlephHeight.Blocks.limit w
  have b := AlephHeight.Blocks.proper w
  exact le_antisymm (projectum_min (AlephHeight.Blocks.injection w (r _ l b)))
    (r.le_projectum l b.le)

end
end OrdinalRecursion.AlephOmega
