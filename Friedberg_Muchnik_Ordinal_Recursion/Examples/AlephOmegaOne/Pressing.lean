module

public import Mathlib.SetTheory.Cardinal.Regular
public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmegaOne.Base

namespace OrdinalRecursion.AlephOmegaOne

@[expose] public section

open Order Ordinal

universe u

abbrev Relation4 := Ordinal.{u} → Ordinal.{u} → Ordinal.{u} → Ordinal.{u} → Prop

def Success (F : Relation4.{u}) (n b t : Ordinal.{u}) : Prop :=
  ∃ m < ω, ∃ γ < ω₁, t < cut γ ∧ ∃ i < b, F n m γ i

def Good (F : Relation4.{u}) : Prop :=
  ∃ b < top, ∀ n < ω, ∀ t < top, ∃ m < ω, ∃ γ < ω₁, t < cut γ ∧ ∃ i < b, F n m γ i

variable {F G : Relation4.{u}}

theorem good_of_rows
    (a : ∀ n < ω, ∃ δ < ω₁, ∀ t < top, Success F n (cut δ) t) : Good F := by
  choose f v g using fun n : ℕ => a n (natCast_lt_omega0 n)
  refine ⟨cut (⨆ n, f n), cut_lt_top.mpr (iSup_lt_omega_one v), ?_⟩
  intro n hn t ht
  obtain ⟨j, rfl⟩ := lt_omega0.mp hn
  obtain ⟨m, hm, γ, hγ, lt, i, hi, p⟩ := g j t ht
  exact ⟨m, hm, γ, hγ, lt, i, hi.trans_le (cut_le_cut.mpr (Ordinal.le_iSup f j)), p⟩

def Bad (F : Relation4.{u}) (n : Ordinal.{u}) : Prop :=
  ∀ δ < ω₁, ∃ b < ω₁, ∀ m < ω, ∀ γ < ω₁, b ≤ γ → ∀ i < cut δ, ¬F n m γ i

theorem bad_row (p : ¬Good F) : ∃ n < ω, Bad F n := by
  by_contra! no
  apply p
  apply good_of_rows
  intro n hn
  by_contra! none
  apply no n hn
  intro δ hδ
  obtain ⟨t, ht, w⟩ := none δ hδ
  obtain ⟨b, hb, s⟩ := cut_cofinal ht
  exact ⟨b, hb, fun m hm γ hγ le i hi x =>
    w ⟨m, hm, γ, hγ, s.trans_le (cut_le_cut.mpr le), i, hi, x⟩⟩

theorem closed_at (f : Set.Iio (ω₁ : Ordinal.{u}) → Set.Iio (ω₁ : Ordinal.{u})) :
    ∃ γ < ω₁, ∀ i < cut γ, ∃ δ, i < cut δ.val ∧ (f δ).val ≤ γ := by
  let a : Set.Iio (ω₁ : Ordinal.{u}) := ⟨0, omega_pos 1⟩
  let g : ℕ → Ordinal.{u} := fun n => (f^[n] a).val
  refine ⟨⨆ n, g n, iSup_lt_omega_one (fun n => (f^[n] a).property), ?_⟩
  intro i z
  rw [cut_eq, isNormal_omega.leftOrdContinuous.map_ciSup bddAbove_of_small] at z
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp z
  refine ⟨f^[n] a, hn.trans_eq (cut_eq _).symm, ?_⟩
  have t := Ordinal.le_iSup g (n + 1)
  simpa only [g, Function.iterate_succ_apply'] using t

theorem pressing
    (h : ∀ n < ω, ∀ m < ω, ∀ γ < ω₁, ∃ i < cut γ, F n m γ i ∨ G m n γ i) :
    Good F ∨ Good G := by
  by_contra! p
  obtain ⟨n, hn, a⟩ := bad_row p.1
  obtain ⟨m, hm, b⟩ := bad_row p.2
  choose f hf u using fun δ : Set.Iio (ω₁ : Ordinal.{u}) => a δ.val δ.property
  choose g hg v using fun δ : Set.Iio (ω₁ : Ordinal.{u}) => b δ.val δ.property
  obtain ⟨γ, hγ, z⟩ := closed_at fun δ => ⟨max (f δ) (g δ), max_lt (hf δ) (hg δ)⟩
  obtain ⟨i, hi, s⟩ := h n hn m hm γ hγ
  obtain ⟨δ, lt, w⟩ := z i hi
  obtain ⟨x, y⟩ := max_le_iff.mp w
  exact s.elim (u δ m hm γ hγ x i lt) (v δ n hn γ hγ y i lt)

end
end OrdinalRecursion.AlephOmegaOne
