module

public import Friedberg_Muchnik_Ordinal_Recursion.EqualCase.Solution
public import Friedberg_Muchnik_Ordinal_Recursion.OrdinalSubset.Solution
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Solution

namespace OrdinalRecursion

@[expose] public section

open Order

universe u
variable {β : Ordinal.{u}}

/-- If β is a nonzero limit ordinal and `β∗ ≤ cf_Σ₁(β)`, there are two weakly
incomparable β-r.e. subsets of `S_β`. -/
theorem weak_incomparable_high (h : IsSuccLimit β) (hc : projectum β ≤ sigmaOneCof β) :
    ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      ∀ i, ¬ Weak Mem (A i) (A (!i)) := by
  obtain ⟨A, a, k⟩ := no_negative_tests_high h hc
  exact ⟨A, a, fun i g => k i g.2⟩

theorem no_negative_tests_subset (h : IsSuccLimit β) (hd : projectumCof β = projectum β) :
    ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      (∀ i x, A i x → Cut (projectum β) x) ∧
      ∀ i, ¬ Test Mem (fun x => ¬ A i x) (A (!i)) := by
  rcases lt_trichotomy (sigmaOneCof β) (projectum β) with lt | eq | lt
  · obtain ⟨s⟩ := Regular.setting_exists h lt hd
    exact ⟨s.Output, s.output_native, fun _ _ g => s.output_cut g, s.no_test⟩
  · exact no_negative_tests_equal h eq
  · exact no_negative_tests_above h lt hd

/-- If β is a nonzero limit ordinal and `cf^β_Σ₁(β∗) = β∗`, there are two weakly
incomparable β-r.e. subsets of β∗. -/
theorem weak_incomparable_regular (h : IsSuccLimit β) (hd : projectumCof β = projectum β) :
    ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      (∀ i x, A i x → Cut (projectum β) x) ∧ ∀ i, ¬ Weak Mem (A i) (A (!i)) := by
  obtain ⟨A, a, u, k⟩ := no_negative_tests_subset h hd
  exact ⟨A, a, u, fun i g => k i g.2⟩

/-- For a nonzero limit ordinal β, the projectum β∗ is recursively regular exactly
when `cf^β_Σ₁(β∗) = β∗`. In this case there are two weakly incomparable β-r.e. subsets of β∗. -/
theorem regularity_and_weak_incomparability (h : IsSuccLimit β) :
    (projectumCof β = projectum β ↔ RecRegular β) ∧
    (projectumCof β = projectum β → ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      (∀ i x, A i x → Cut (projectum β) x) ∧ ∀ i, ¬ Weak Mem (A i) (A (!i))) :=
  ⟨(recRegular_iff h).symm, weak_incomparable_regular h⟩

end
end OrdinalRecursion
