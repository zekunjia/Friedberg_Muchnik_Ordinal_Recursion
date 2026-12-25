module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelPartitions
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelColors
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanSplitting

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order

universe u
variable {L : Obj height.{u}} {F D A : Obj height.{u} → Prop}

theorem lists_matrix (f : Matrix F) (c : Cofinal L) :
    ∃ S, Matrix S ∧ Equivalent (Success S) (Lists L F) := by
  obtain ⟨G, g⟩ := injection (alphabet L)
  exact ⟨_, test_matrix L G f, (test_offers c.below c.unbounded g f).trans limit
    (lists_equivalent c.below c.unbounded f).symm⟩

/-- Every cofinal set of cardinal levels can be partitioned into two
cofinal sets on each of which the list test is strictly weaker. -/
theorem level_division (f : Matrix F) (b : ¬ StrictPredicate Mem (Success F)) (c : Cofinal L) :
    ∃ Z, Division F L Z ∧ ∀ z, Mem z (Z false) → ¬ Mem z (Z true) := by
  obtain ⟨S, s, e⟩ := lists_matrix f c
  have d : ¬ StrictPredicate Mem (Success S) :=
    fun a => b ((lists_strict_iff c.below c.unbounded c.card f).1 (strict_of_offers e.2 a))
  obtain ⟨R, r⟩ := catalog_exists.{u}
  obtain ⟨T, t, y⟩ := intervals c s f r d
  obtain ⟨Z, z, u, v⟩ := both_colors T L
  exact ⟨Z, ⟨z, fun i => (v i).cofinal c t y, fun i h => (v i).omits t y r
    (e.1.trans limit h)⟩, u⟩

/-- Both factors are represented by restrictions to cofinal sets of
levels. Each is strictly above the recursive half-jump. -/
theorem level_split (f : Matrix F) (b : ¬ StrictPredicate Mem (Success F))
    (c : Cofinal L) (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (w : Weak Mem (diagonal limit) D) (a : Represents D (Lists L F) A) :
    ∃ Z X, Division F L Z ∧ (∀ z, Mem z (Z false) → ¬ Mem z (Z true)) ∧
      NontrivialDegreeSplitting limit A X ∧
      ∀ i, Represents D (Lists (Z i) F) (X i) ∧ StrictlyBelow D (X i) := by
  obtain ⟨Z, z, d⟩ := level_division f b c
  obtain ⟨X, p, q⟩ := split_of_division f n m w a z
  exact ⟨Z, X, z, d, p, fun i => ⟨q i, split_above p n m i⟩⟩

private theorem split_below_irreducible {B : Obj height.{u} → Prop}
    (f : Matrix F) (b : ¬ StrictPredicate Mem (Success F))
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (w : Weak Mem (diagonal limit) D) (a : Realizes F A)
    (ir : ¬ ∃ X, NontrivialDegreeSplitting limit (join limit D A) X) (c : Cofinal L)
    (p : Represents D (Lists L F) B) :
    StrictlyBelow D B ∧
      StrictlyBelow B (join limit D A) ∧ ∃ X, NontrivialDegreeSplitting limit B X ∧
        ∀ i, StrictlyBelow D (X i) ∧ ∃ Y, NontrivialDegreeSplitting limit (X i) Y := by
  obtain ⟨Z, X, z, _, d, v⟩ := level_split f b c n m w p
  have u := (lists_equivalent c.below c.unbounded f).1.trans limit (offers_to_matrix c.below f)
  have y : Strong Mem B (join limit D A) := (le_join_right limit).trans
    ((offers_iff limit n m w p.1 a.1).1 (p.2.2.2.trans limit (u.trans limit a.2.1)))
  refine ⟨nonbottom c f b n m w p, ⟨y, fun r => ir
    ⟨X, d.replace limit ⟨y, r⟩ d.1 (fun _ => ⟨Strong.refl _ _, Strong.refl _ _⟩)⟩⟩,
    X, d, fun i => ⟨(v i).2, ?_⟩⟩
  obtain ⟨_, Y, _, _, t, _⟩ := level_split f b (z.2.1 i) n m w (v i).1
  exact ⟨Y, t⟩

theorem below_irreducible (f : Matrix F) (b : ¬ StrictPredicate Mem (Success F))
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (w : Weak Mem (diagonal limit) D) (a : Realizes F A)
    (ir : ¬ ∃ X, NontrivialDegreeSplitting limit (join limit D A) X) (c : Cofinal L) :
    ∃ B, Represents D (Lists L F) B ∧ StrictlyBelow D B ∧
      StrictlyBelow B (join limit D A) ∧ ∃ X, NontrivialDegreeSplitting limit B X ∧
        ∀ i, StrictlyBelow D (X i) ∧ ∃ Y, NontrivialDegreeSplitting limit (X i) Y := by
  obtain ⟨B, p, _⟩ := list_representative c f n m w
  exact ⟨B, p, split_below_irreducible f b n m w a ir c p⟩

end OrdinalRecursion.Splitting.Friedman.Levels

namespace OrdinalRecursion.Splitting.Friedman

universe u

/-- At the Friedman ordinal one enumerable strong degree strictly between
the least nonzero enumerable degree and the complete degree has three representatives.
Every enumerable partition of the first has comparable parts. The second has
a partition into incomparable parts with smaller join, but no enumerable partition
realizes a nontrivial splitting of its degree. A partition of the third does. -/
theorem three_partitions :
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
  obtain ⟨F, f, b⟩ := exists_nonstrict_matrix.{u}
  exact Levels.three_partitions f fun _ c =>
    (Levels.level_division f b c).imp fun _ d => d.1

/-- At the Friedman ordinal there are enumerable strong degrees strictly
between the half-jump and the complete degree, one strictly below the other.
The higher is join-irreducible. The lower has three representatives with
different splitting properties. Each part of every enumerable partition
of the first has degree at most the half-jump or degree equal to that of the whole set. -/
theorem three_partitions_with_dichotomy :
    ∃ D X A : Obj height.{u} → Prop,
      Native1 Mem D ∧ Native1 Mem (fun x => ¬ D x) ∧ Weak Mem (diagonal limit) D ∧
      Native1 Mem X ∧ Native1 Mem A ∧
      StrictlyBelow D A ∧ StrictlyBelow A X ∧ StrictlyBelow X (diagonal limit) ∧
      (∀ Y : Bool → Obj height → Prop, (∀ i, Native1 Mem (Y i)) →
        SameDegree X (join limit (Y false) (Y true)) → ∃ i, SameDegree X (Y i)) ∧
      (∀ Z, Partition A Z → ∀ i, Strong Mem (Z i) D ∨ SameDegree (Z i) A) ∧
      (∀ Z, Partition A Z → Strong Mem (Z false) (Z true) ∨ Strong Mem (Z true) (Z false)) ∧
      (∃ B, Native1 Mem B ∧ SameDegree A B ∧
        (∃ Z, IncomparablePartitionWithSmallerJoin limit B Z ∧ ∀ i, StrictlyBelow D (Z i)) ∧
        ¬ ∃ Z, RealizesNontrivialSplitting limit B Z) ∧
      (∃ C, Native1 Mem C ∧ SameDegree A C ∧
        ∃ Z, RealizesNontrivialSplitting limit C Z ∧ ∀ i, StrictlyBelow D (Z i)) := by
  obtain ⟨D, n, m, w, _⟩ := least_nonzero.{u}
  obtain ⟨F, f, b, e⟩ := exclusion.{u}
  obtain ⟨U, r, _⟩ := f.realize
  let X := join limit D U
  have nx : Native1 Mem X := join_native limit n r.1
  have no : ¬ ∃ Y, NontrivialDegreeSplitting limit X Y := irreducible f e r n m w
  obtain ⟨_, Z, _, _, _, split, _⟩ := diagonal_realizes_splitting.{u}
  obtain ⟨top, ir⟩ := below_complete_and_join_irreducible nx no ⟨Z, split.2⟩
  obtain ⟨L, l, _⟩ := Levels.all_levels.{u}
  obtain ⟨A, a, g, _⟩ := Levels.list_representative l f n m w
  obtain ⟨da, ax, Y, d, t⟩ := Levels.split_below_irreducible f b n m w r no l a
  obtain ⟨_, k⟩ := (t false).2
  exact ⟨D, X, A, n, m, w, nx, a.1, da, ax, top, ir,
    fun _ p i => part_dichotomy g n m w da p i, changing_representatives a.1 n m w g d k⟩

/-- At the Friedman ordinal there are enumerable strong degrees strictly
between the half-jump and the complete degree, one strictly below the other.
The higher is join-irreducible. The lower has three representatives with
different splitting properties. -/
theorem intermediate_with_three_partitions :
    ∃ D X A : Obj height.{u} → Prop,
      Native1 Mem D ∧ Native1 Mem (fun x => ¬ D x) ∧ Weak Mem (diagonal limit) D ∧
      Native1 Mem X ∧ Native1 Mem A ∧
      StrictlyBelow D A ∧ StrictlyBelow A X ∧ StrictlyBelow X (diagonal limit) ∧
      (∀ Y : Bool → Obj height → Prop, (∀ i, Native1 Mem (Y i)) →
        SameDegree X (join limit (Y false) (Y true)) → ∃ i, SameDegree X (Y i)) ∧
      (∀ Z, Partition A Z → Strong Mem (Z false) (Z true) ∨ Strong Mem (Z true) (Z false)) ∧
      (∃ B, Native1 Mem B ∧ SameDegree A B ∧
        (∃ Z, IncomparablePartitionWithSmallerJoin limit B Z ∧ ∀ i, StrictlyBelow D (Z i)) ∧
        ¬ ∃ Z, RealizesNontrivialSplitting limit B Z) ∧
      (∃ C, Native1 Mem C ∧ SameDegree A C ∧
        ∃ Z, RealizesNontrivialSplitting limit C Z ∧ ∀ i, StrictlyBelow D (Z i)) := by
  obtain ⟨D, X, A, n, m, w, nx, na, da, ax, top, ir, _, rest⟩ := three_partitions_with_dichotomy.{u}
  exact ⟨D, X, A, n, m, w, nx, na, da, ax, top, ir, rest⟩

end OrdinalRecursion.Splitting.Friedman
