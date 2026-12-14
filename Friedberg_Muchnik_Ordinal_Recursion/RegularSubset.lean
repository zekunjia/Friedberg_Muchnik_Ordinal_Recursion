module

public import Friedberg_Muchnik_Ordinal_Recursion.ReductionVariants
public import Friedberg_Muchnik_Ordinal_Recursion.HighSolution
public import Friedberg_Muchnik_Ordinal_Recursion.RegularEqual
public import Friedberg_Muchnik_Ordinal_Recursion.RegularSubsetAbove

namespace OrdinalRecursion

@[expose] public section

open Order

universe u
variable {β : Ordinal.{u}}

/-- If the Σ₁ cofinality of β is at least its projectum, two β-r.e. sets are weakly incomparable. -/
theorem weak_incomparable_high (h : IsSuccLimit β) (hc : projectum β ≤ c β) :
    ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      ∀ i, ¬ Weak Mem (A i) (A (!i)) := by
  obtain ⟨A, a, k⟩ := no_negative_tests_high h hc
  exact ⟨A, a, fun i g => k i g.2⟩

theorem no_negative_tests_subset (h : IsSuccLimit β) (hd : d β = projectum β) :
    ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      (∀ i x, A i x → Cut (projectum β) x) ∧
      ∀ i, ¬ Test Mem (fun x => ¬ A i x) (A (!i)) := by
  rcases lt_trichotomy (c β) (projectum β) with lt | eq | lt
  · obtain ⟨s⟩ := Regular.setting_exists h lt hd
    exact ⟨s.Output, s.output_native, fun _ _ g => s.output_cut g, s.no_test⟩
  · exact no_negative_tests_equal h eq
  · exact no_negative_tests_above h lt hd

/-- If the projectum is recursively regular, it has two weakly incomparable β-r.e. subsets. -/
theorem weak_incomparable_regular (h : IsSuccLimit β) (hd : d β = projectum β) :
    ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      (∀ i x, A i x → Cut (projectum β) x) ∧ ∀ i, ¬ Weak Mem (A i) (A (!i)) := by
  obtain ⟨A, a, u, k⟩ := no_negative_tests_subset h hd
  exact ⟨A, a, u, fun i g => k i g.2⟩

/-- The projectum p is recursively regular exactly when d = p. In that case there are
weakly incomparable β-r.e. subsets of p. -/
theorem regularity_and_weak_incomparability (h : IsSuccLimit β) :
    (d β = projectum β ↔ RecRegular β) ∧
    (d β = projectum β → ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      (∀ i x, A i x → Cut (projectum β) x) ∧ ∀ i, ¬ Weak Mem (A i) (A (!i))) :=
  ⟨(regular_iff h).symm, weak_incomparable_regular h⟩

end
end OrdinalRecursion
