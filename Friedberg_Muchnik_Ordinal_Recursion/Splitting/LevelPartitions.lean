module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelDegrees

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order

universe u
variable {F : Obj height.{u} → Prop}

theorem three_partitions (f : Matrix F)
    (div : ∀ L, Cofinal L → ∃ Z, Division F L Z) :
    ∃ D A : Obj height.{u} → Prop, Native1 Mem D ∧ Native1 Mem A ∧
      StrictlyBelow (fun _ => False) D ∧
      (∀ B, Native1 Mem B → ¬ Strong Mem B (fun _ => False) → Strong Mem D B) ∧
      StrictlyBelow D A ∧ StrictlyBelow A (diagonal limit) ∧
      (∀ Z, Partition A Z → Strong Mem (Z false) (Z true) ∨ Strong Mem (Z true) (Z false)) ∧
      (∃ B, Native1 Mem B ∧ SameDegree A B ∧
        (∃ Z, IncomparablePartitionWithSmallerJoin limit B Z ∧ ∀ i, StrictlyBelow D (Z i)) ∧
        ¬ ∃ Z, RealizesNontrivialSplitting limit B Z) ∧
      (∃ C, Native1 Mem C ∧ SameDegree A C ∧
        ∃ Z, RealizesNontrivialSplitting limit C Z ∧ ∀ i, StrictlyBelow D (Z i)) := by
  obtain ⟨D, n, m, w, d, _, least, _⟩ := least_nonzero.{u}
  obtain ⟨L, l, _⟩ := all_levels.{u}
  obtain ⟨B, b, _⟩ := list_representative l f n m w
  obtain ⟨Z, z⟩ := div L l
  obtain ⟨X, p, r⟩ := split_of_division f n m w b z
  obtain ⟨A, a, g, _⟩ := list_representative (z.2.1 false) f n m w
  have e := a.unique limit n m w (r false)
  have u : StrictlyBelow A (diagonal limit) :=
    ⟨diagonal_complete limit a.1, fun h => (p.2.1 false).2
      ((diagonal_complete limit b.1).trans (h.trans e.1))⟩
  obtain ⟨T, t⟩ := div _ (z.2.1 false)
  obtain ⟨Y, q, s⟩ := split_of_division f n m w a t
  obtain ⟨U, v⟩ := div _ (t.2.1 false)
  obtain ⟨W, k, _⟩ := split_of_division f n m w (s false) v
  exact ⟨D, A, n, a.1, d, least,
    ⟨a.2.1, fun h => (split_above q n m false).2 ((q.2.1 false).1.trans h)⟩, u,
    changing_representatives a.1 n m w g q k⟩

end OrdinalRecursion.Splitting.Friedman.Levels
