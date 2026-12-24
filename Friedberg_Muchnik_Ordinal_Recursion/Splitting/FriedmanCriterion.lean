module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanProbe
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Degrees

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order

universe u
variable {F A D : Obj height.{u} → Prop}

theorem irreducible (f : Matrix F) (a : Exclusion F) (p : Realizes F A)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (w : Weak Mem (diagonal limit) D) :
    ¬ ∃ X, NontrivialDegreeSplitting limit (join limit D A) X := by
  rintro ⟨X, s⟩
  obtain ⟨Y, d, _⟩ := refine_split f p n m w s
  exact no_refinement f a d

theorem below_complete_and_join_irreducible (n : Native1 Mem A)
    (no : ¬ ∃ X, NontrivialDegreeSplitting limit A X)
      (s : ∃ X, NontrivialDegreeSplitting limit.{u} (diagonal limit) X) :
    StrictlyBelow A (diagonal limit) ∧
      ∀ X : Bool → Obj height → Prop, (∀ i, Native1 Mem (X i)) →
        SameDegree A (join limit (X false) (X true)) → ∃ i, SameDegree A (X i) := by
  have d := diagonal_complete limit n
  refine ⟨⟨d, ?_⟩, ?_⟩
  · intro r
    obtain ⟨X, x⟩ := s
    exact no ⟨X, x.replace limit ⟨r, d⟩ x.1 (fun _ => ⟨Strong.refl _ _, Strong.refl _ _⟩)⟩
  · intro X x e
    by_contra q
    have low (i) := (join_factor (X := X) limit i).trans e.2
    exact no ⟨X, x, fun i => ⟨low i, fun r => q ⟨i, r, low i⟩⟩, e⟩

/-- Sufficient conditions for a matrix to represent an intermediate
join-irreducible strong enumerable degree at the Friedman ordinal. -/
theorem intermediate_of_exclusion (f : Matrix F) (a : Exclusion F)
    (b : ¬ StrictPredicate Mem (Success F)) (p : Realizes F A)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (w : Weak Mem (diagonal limit) D)
    (s : ∃ X, NontrivialDegreeSplitting limit.{u} (diagonal limit) X) :
    ∃ B, Native1 Mem B ∧ StrictlyBelow D B ∧ StrictlyBelow B (diagonal limit) ∧
      ∀ X : Bool → Obj height → Prop, (∀ i, Native1 Mem (X i)) →
        SameDegree B (join limit (X false) (X true)) → ∃ i, SameDegree B (X i) := by
  refine ⟨_, join_native limit n p.1, ⟨le_join_left limit, fun t => b ((p.least_iff n m w).mp
    ⟨t, le_join_left limit⟩)⟩, ?_⟩
  exact below_complete_and_join_irreducible (join_native limit n p.1) (irreducible f a p n m w) s

end
end OrdinalRecursion.Splitting.Friedman
