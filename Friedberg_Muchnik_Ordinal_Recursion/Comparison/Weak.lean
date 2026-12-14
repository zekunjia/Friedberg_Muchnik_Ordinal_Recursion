module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Solution
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Solution

namespace OrdinalRecursion

@[expose] public section

open Order Ordinal

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β)

def WeakComparable (β : Ordinal.{u}) : Prop :=
  ∀ A B : Obj β → Prop, Native1 Mem A → Native1 Mem B → Weak Mem A B ∨ Weak Mem B A

include h

theorem weak_incomparable_of_not_cof_below (outside : ¬ CofBelow β) :
    ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      ∀ i, ¬ Weak Mem (A i) (A (!i)) := by
  obtain ⟨A, n, f⟩ : ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      ∀ i, ¬ Test Mem (fun x => ¬A i x) (A (!i)) := by
    rcases le_or_gt (projectum β) (sigmaOneCof β) with hi | small
    · exact no_negative_tests_high h hi
    have regular := (projectumCof_le h).eq_or_lt.resolve_right fun lt => outside ⟨small, lt⟩
    exact no_negative_tests_regular h small regular
  exact ⟨A, n, fun i w => f i w.2⟩

theorem WeakComparable.cof_below (all : WeakComparable β) : CofBelow β := by
  by_contra outside
  obtain ⟨A, n, f⟩ := weak_incomparable_of_not_cof_below h outside
  exact (all (A false) (A true) (n false) (n true)).elim (f false) (f true)

end

end OrdinalRecursion
