module

public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmega.Enumeration
public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmegaOne.Comparison

namespace OrdinalRecursion

@[expose] public section
open Ordinal Order AlephOmega

universe u
variable {ι ρ σ : Ordinal.{u}}

/-- The ordinal ρ is the infinite cardinal of L at index ι, counting from zero. -/
def IsAlephL (ι ρ : Ordinal.{u}) : Prop :=
  ω ≤ ρ ∧ LCardinal ρ ∧ ∃ f : Set.Iio ι → Ordinal.{u}, StrictMono f ∧
    ∀ μ, (∃ j, f j = μ) ↔ ω ≤ μ ∧ μ < ρ ∧ LCardinal μ

theorem IsAlephL.not_lt (r : IsAlephL ι ρ) (s : IsAlephL ι σ) : ¬ ρ < σ := by
  intro lt
  obtain ⟨w, c, f, hf, a⟩ := r
  obtain ⟨_, _, g, hg, b⟩ := s
  obtain ⟨j, eq⟩ := (b ρ).mpr ⟨w, lt, c⟩
  have below (i) := (a (f i)).mp ⟨i, rfl⟩
  choose t e using fun i => (b (f i)).mpr
    ⟨(below i).1, (below i).2.1.trans lt, (below i).2.2⟩
  have m : StrictMono t := by
    intro x y h
    rw [← hg.lt_iff_lt, e, e]
    exact hf h
  have h := hg.monotone (m.le_apply (x := j))
  rw [eq, e] at h
  exact (below j).2.1.not_ge h

theorem IsAlephL.unique (r : IsAlephL ι ρ) (s : IsAlephL ι σ) : ρ = σ :=
  le_antisymm (le_of_not_gt (s.not_lt r)) (le_of_not_gt (r.not_lt s))

theorem AlephOmega.isAlephL : IsAlephL ω alpha.{u} := by
  refine ⟨omega_lt_alpha.le, alpha_card, fun i => enumeration i.val, ?_, ?_⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ h
    obtain ⟨m, rfl⟩ := lt_omega0.mp hi
    obtain ⟨n, rfl⟩ := lt_omega0.mp hj
    change enumeration m < enumeration n
    rw [enumeration_nat, enumeration_nat]
    exact seq_mono (Nat.cast_lt.mp (show (m : Ordinal.{u}) < n from h))
  · intro μ
    rw [← seq_iff]
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨n, rfl⟩ := lt_omega0.mp hi
      exact ⟨n, enumeration_nat n⟩
    · rintro ⟨n, rfl⟩
      exact ⟨⟨_, natCast_lt_omega0 n⟩, enumeration_nat n⟩

namespace AlephOmegaOne

theorem isAlephL (v : Constructible.{u}) : IsAlephL ω₁ top.{u} := by
  refine ⟨omega_below.le, external _, fun i => cut i.val,
    fun _ _ h => cut_lt_cut.mpr h, ?_⟩
  intro μ
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨Cardinal.omega0_le_ord.mpr (Cardinal.aleph0_le_aleph _),
      cut_lt_top.mpr i.property, external _⟩
  · rintro ⟨w, b, c⟩
    have card := c height limit (b.trans below)
    have z : Indices.InfiniteCard limit below (point limit (b.trans below)) := by
      refine ⟨(cut_point limit _).mpr b, (cut_point limit _).not.mpr w.not_gt, ?_⟩
      intro y hy G _ g
      obtain ⟨δ, hd, rfl⟩ := (cut_iff limit (b.trans below).le y).mp hy
      exact card.2 δ hd (g.target limit (b.trans below) (hd.trans (b.trans below)))
    obtain ⟨j, rfl⟩ := (Indices.infinite_card_point v limit below b).mp z
    exact ⟨⟨j, cut_lt_top.mp b⟩, rfl⟩

/-- Assume V = L and let `β = ℵ^L_{ω₁} · ω`. Any two β-r.e. subsets of `S_β` are
weakly comparable. Moreover, `cf_Σ₁(β) < β∗` and `cf^β_Σ₁(β∗) < β∗`. -/
theorem weak_comparison_at_aleph (v : Constructible.{u}) (r : IsAlephL ω₁ ρ) :
    WeakComparable (ρ * ω) ∧ CofBelow (ρ * ω) := by
  rw [r.unique (isAlephL v)]
  exact weak_comparison_and_cofinalities v

end AlephOmegaOne
end
end OrdinalRecursion
