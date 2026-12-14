module

public import Friedberg_Muchnik_Ordinal_Recursion.AlephOmega
public import Friedberg_Muchnik_Ordinal_Recursion.Results
public import Friedberg_Muchnik_Ordinal_Recursion.AlephOmegaOneComparison

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order

universe u

/-- At β = ℵ^L_ω · ω the projectum is ℵ^L_ω and both Σ₁ cofinalities are ω. -/
theorem AlephOmega.minima :
    projectum AlephOmega.height.{u} = AlephOmega.alpha ∧
    c AlephOmega.height.{u} = ω ∧ d AlephOmega.height.{u} = ω :=
  ⟨AlephOmega.projectum_eq, AlephOmega.c_eq, AlephOmega.d_eq⟩

theorem AlephOmega.disagreement_at_height :
    DisagreementAt AlephOmega.limit.{u} (codedTable AlephOmega.limit) :=
  full_support_disagreement AlephOmega.height AlephOmega.limit AlephOmega.cof_below

/-- For some nonzero limit β the Σ₁ cofinalities of β and its projectum p are below p,
and every proposed strong reduction between two fixed β-r.e. subsets of p fails
on some (P, ∅) with P of order type p. -/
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

theorem d_eq (v : Constructible.{u}) : d height.{u} = ω₁ := by
  rw [d, p_eq]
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

/-- Under V = L, at β = ℵ_{ω₁} · ω the projectum is ℵ_{ω₁} and
the Σ₁ cofinalities of β and of the projectum are ω and ω₁, respectively. -/
theorem minima (v : Constructible.{u}) :
    projectum height.{u} = top ∧ c height.{u} = ω ∧ d height.{u} = ω₁ :=
  ⟨p_eq, c_eq, d_eq v⟩

theorem disagreement_at_height (v : Constructible.{u}) : DisagreementAt limit.{u} (codedTable limit) :=
  full_support_disagreement height limit (weak_comparison_and_cofinalities v).2

/-- Under V = L, at β = ℵ_{ω₁} · ω two β-r.e. sets are weakly comparable
and strongly incomparable. -/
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
