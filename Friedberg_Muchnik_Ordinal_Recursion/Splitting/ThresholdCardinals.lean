module

public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.Second

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

theorem kappa_card (h : IsSuccLimit β) (p : kappa β < β) : MCardinal β (kappa β) := by
  refine ⟨p, ?_⟩
  rintro δ hd ⟨g, hg, inj⟩
  obtain ⟨f, hf, cof⟩ := strict_cofinal_map h
  have a := hg.inverse_internal h inj (kappa_limit h).pos
  obtain ⟨b, hb, bd⟩ := (hf.comp h a.native.toStrict).bounded h hd
  obtain ⟨i, hi, ge⟩ := cof b hb
  have t := bd _ (hg.maps i hi)
  rw [Function.comp_apply, InternalMap.inverse_left inj hi] at t
  exact t.not_ge ge

theorem theta_card (h : IsSuccLimit β) (hp : theta β < β) : MCardinal β (theta β) := by
  refine ⟨hp, ?_⟩
  rintro δ hd ⟨g, hg, inj⟩
  have z := omega0_pos.trans_le (omega_le_theta h)
  have m := hg.inverse_internal h inj z
  apply hd.not_ge
  apply theta_min
  apply m.native.toStrict.pull_list h _ (theta_spec h (names h))
  exact fun j hj => ⟨g j, hg.maps _ hj, InternalMap.inverse_left inj hj⟩

end OrdinalRecursion.Splitting
