module

public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.Internal

namespace OrdinalRecursion.AlephHeight

@[expose] public section

open Ordinal Order Cardinal

universe u

variable {a : Cardinal.{u}} {α β γ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}

theorem card_le (maps : ∀ i < α, f i < γ) (inj : Set.InjOn f (Set.Iio α)) :
    α.card ≤ γ.card := by
  let g : Set.Iio α → Set.Iio γ := fun x => ⟨f x, maps x x.property⟩
  have e : Function.Injective g :=
    fun i j eq => Subtype.ext (inj i.property j.property (congrArg Subtype.val eq))
  have p := Cardinal.mk_le_of_injective e
  rwa [cardinalMk_Iio, cardinalMk_Iio, Cardinal.lift_le] at p

theorem ord_mCardinal (_h : IsSuccLimit β) (lt : a.ord < β) : MCardinal β a.ord := by
  refine ⟨lt, ?_⟩
  rintro δ hd ⟨f, g, i⟩
  have c := card_le g.maps i
  rw [card_ord] at c
  exact hd.not_ge (ord_le.mpr c)

theorem ord_le_projectum (h : IsSuccLimit β) (le : a.ord ≤ β) : a.ord ≤ projectum β := by
  obtain ⟨_, m, i⟩ := projectum_spec h
  exact ord_le.mpr ((ord_le.mp le).trans (card_le m.maps i))

theorem positive (ha : ℵ₀ ≤ a) : 0 < a.ord :=
  omega0_pos.trans_le (omega0_le_ord.mpr ha)

theorem proper (ha : ℵ₀ ≤ a) : a.ord < a.ord * ω := by
  simpa using (mul_lt_mul_iff_right₀ (positive ha)).mpr one_lt_omega0

theorem limit (ha : ℵ₀ ≤ a) : IsSuccLimit (a.ord * ω) :=
  isSuccLimit_mul_right (positive ha) isSuccLimit_omega0

end
end OrdinalRecursion.AlephHeight
