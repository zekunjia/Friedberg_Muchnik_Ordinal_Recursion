module

public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmega.Cofinalities
public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmegaOne.Comparison
public import Friedberg_Muchnik_Ordinal_Recursion.Results

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order

universe u

/-- At `β = ℵ^L_ω · ω`, we have `β∗ = ℵ^L_ω` and `cf_Σ₁(β) = cf^β_Σ₁(β∗) = ω`. -/
theorem AlephOmega.minima :
    projectum AlephOmega.height.{u} = AlephOmega.alpha ∧
    sigmaOneCof AlephOmega.height.{u} = ω ∧ projectumCof AlephOmega.height.{u} = ω :=
  ⟨AlephOmega.projectum_eq, AlephOmega.sigmaOneCof_eq, AlephOmega.projectumCof_eq⟩

theorem AlephOmega.disagreement_at_height :
    DisagreementAt AlephOmega.limit.{u} (codedTable AlephOmega.limit) :=
  full_support_disagreement AlephOmega.height AlephOmega.limit AlephOmega.cof_below

/-- Some nonzero limit ordinal β satisfies `cf_Σ₁(β) < β∗` and `cf^β_Σ₁(β∗) < β∗`
and admits two β-r.e. subsets of β∗, each containing 0 and omitting 1, for which
every section of `codedTable` fails in each direction on some positive input
`(P, ∅)` with `P ∈ S_β`, `P ⊆ β∗` and `otp(P) = β∗`. The proof takes `β = ℵ^L_ω · ω`. -/
theorem exists_level_with_full_support_disagreement :
    ∃ β : Ordinal.{u}, ∃ h : IsSuccLimit β, CofBelow β ∧ DisagreementAt h (codedTable h) :=
  ⟨AlephOmega.height, AlephOmega.limit, AlephOmega.cof_below, AlephOmega.disagreement_at_height⟩

namespace AlephOmegaOne

theorem constructible_iff :
    Constructible.{u} ↔ ∀ X : ZFSet.{u}, ∃ a : Ordinal.{u}, X ∈ J a := by
  constructor
  · intro v X
    obtain ⟨β, h⟩ := v X
    exact ⟨β / ω, h⟩
  · intro v X
    obtain ⟨a, h⟩ := v X
    exact ⟨ω * a, by rwa [S_omega0_mul]⟩

theorem projectumCof_eq (v : Constructible.{u}) : projectumCof height.{u} = ω₁ := by
  rw [projectumCof, projectum_eq]
  apply le_antisymm
  · apply recCof_min
    refine ⟨omega_one_lt_top.le, cut, ⟨(omega_one_lt_top.trans below).le, below.le,
      fun _ hi => cut_lt_top.mpr hi, native_cut v⟩, ?_⟩
    intro t ht
    obtain ⟨γ, hg, l⟩ := cut_cofinal ht
    exact ⟨γ, hg, l.le⟩
  · apply le_of_not_gt
    intro lt
    obtain ⟨_, f, g, cofinal⟩ := recCof_spec limit.{u} below.le
    let : Countable (Set.Iio (recCof height.{u} top)) :=
      (Cardinal.countable_Iio_of_lt_omega_one lt).to_subtype
    choose t ht g' using fun i : Set.Iio (recCof height.{u} top) =>
      cut_cofinal (g.maps _ i.property)
    have hsup := iSup_lt_omega_one ht
    obtain ⟨i, hi, b⟩ := cofinal _ (cut_lt_top.mpr hsup)
    exact (g' ⟨i, hi⟩).not_ge ((cut_le_cut.mpr (Ordinal.le_iSup t ⟨i, hi⟩)).trans b)

/-- Assume V = L and let `β = ℵ^L_{ω₁} · ω`. Then `β∗ = ℵ^L_{ω₁}`,
`cf_Σ₁(β) = ω` and `cf^β_Σ₁(β∗) = ω₁`. -/
theorem minima (v : Constructible.{u}) :
    projectum height.{u} = top ∧ sigmaOneCof height.{u} = ω ∧ projectumCof height.{u} = ω₁ :=
  ⟨projectum_eq, sigmaOneCof_eq, projectumCof_eq v⟩

theorem disagreement_at_height (v : Constructible.{u}) :
    DisagreementAt limit.{u} (codedTable limit) :=
  full_support_disagreement height limit (weak_comparison_and_cofinalities v).2

/-- Assume V = L and let `β = ℵ^L_{ω₁} · ω`. There are two β-r.e. subsets of β∗
that are strongly incomparable and weakly comparable. Each contains 0 and omits 1.
Every section of `codedTable` fails in each direction on some positive input
`(P, ∅)` with `P ∈ S_β`, `P ⊆ β∗` and `otp(P) = β∗`. -/
theorem separation (v : Constructible.{u}) :
    ∃ A : Bool → Obj height.{u} → Prop, Normalized limit A ∧
      Disagreements Mem (codedTable limit) (ops limit).empty
        (FullSupport (projectum height)) A ∧
      (∀ i, ¬ Strong Mem (A i) (A (!i))) ∧
      (Weak Mem (A false) (A true) ∨ Weak Mem (A true) (A false)) := by
  obtain ⟨A, norm, diff⟩ := disagreement_at_height v
  exact ⟨A, norm, diff, diff.not_strong (ops limit).empty_spec
    (codedTable_spec limit).2, compare v _ _⟩

end AlephOmegaOne
end
end OrdinalRecursion
