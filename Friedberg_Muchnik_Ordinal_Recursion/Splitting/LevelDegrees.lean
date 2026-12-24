module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelUnions
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FamilyDegrees
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanDiagonal
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelNonbottom

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {L K M P : Obj height.{u}} {F A B D : Obj height.{u} → Prop}
  {X : Bool → Obj height.{u} → Prop}

structure Cofinal (L : Obj height.{u}) : Prop where
  below : Included L rows
  unbounded : Unbounded L
  card : ∀ U, Mem U L → Card U

theorem all_levels : ∃ L : Obj height.{u}, Cofinal L ∧ ∀ U, Card U → Mem U L := by
  obtain ⟨L, l⟩ := (bounded_card limit.{u} proper (Term.coord 0)).separate (p := Card) rows
  refine ⟨L, ⟨fun _ m => ((l _).1 m).1, ?_, fun _ m => ((l _).1 m).2⟩, ?_⟩
  · intro U m
    obtain ⟨i, hi, rfl⟩ := (cut_iff limit proper.le U).mp m
    obtain ⟨j, hj, a⟩ := cofinal hi
    exact ⟨segment hj, (l _).2 ⟨segment_cut hj, j, hj, rfl⟩,
      fun _ d => toZFSet_subset_toZFSet_iff.mpr a.le d⟩
  · rintro U ⟨i, hi, e⟩
    obtain rfl : U = segment hi := Subtype.ext e.symm
    exact (l _).2 ⟨segment_cut hi, i, hi, rfl⟩

theorem list_representative (c : Cofinal L) (f : Matrix F)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal limit) D) :
    ∃ A, Represents D (Lists L F) A ∧ FamilyDichotomy (positive A) ∧
      ∀ Y, Partition A Y → Strong Mem (Y false) (Y true) ∨ Strong Mem (Y true) (Y false) := by
  obtain ⟨A, a, d, e, g, q⟩ := representative c.below c.unbounded f n m wk
  exact ⟨A, ⟨a, d, (lists_equivalent c.below c.unbounded f).trans limit e.symm⟩, g,
    fun Y t => (q _ t).2⟩

theorem nonbottom (c : Cofinal L) (f : Matrix F) (p : ¬ StrictPredicate Mem (Success F))
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal limit) D)
    (r : Represents D (Lists L F) A) : StrictlyBelow D A := by
  refine ⟨r.2.1, fun s => p ((lists_strict_iff c.below c.unbounded c.card f).1 ?_)⟩
  exact strict_of_offers r.2.2.1 ((strong_iff_strict_positive limit n m wk r.1).1 s)

/-- At the Friedman ordinal there is an enumerable set of degree strictly
above the least nonzero enumerable degree with no enumerable partition
into incomparable parts. -/
theorem above_least_without_incomparable :
    ∃ D A : Obj height.{u} → Prop, Native1 Mem D ∧ Native1 Mem A ∧
      StrictlyBelow (fun _ => False) D ∧
      (∀ B, Native1 Mem B → ¬ Strong Mem B (fun _ => False) → Strong Mem D B) ∧
      StrictlyBelow D A ∧ FamilyDichotomy (positive A) ∧
      ∀ Y, Partition A Y → Strong Mem (Y false) (Y true) ∨ Strong Mem (Y true) (Y false) := by
  obtain ⟨D, n, m, w, d, _, t, _⟩ := least_nonzero.{u}
  obtain ⟨F, f, u⟩ := exists_nonstrict_matrix.{u}
  obtain ⟨L, l, _⟩ := all_levels.{u}
  obtain ⟨A, a, g, e⟩ := list_representative l f n m w
  exact ⟨D, A, n, a.1, d, t, nonbottom l f u n m w a, g, e⟩

def Division (F : Obj height.{u} → Prop) (L : Obj height) (Z : Bool → Obj height) :=
  Join Mem L (Z false) (Z true) ∧ (∀ i, Cofinal (Z i)) ∧
    ∀ i, ¬ Offers (Lists L F) (Lists (Z i) F)

theorem split_of_division (f : Matrix F)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (w : Weak Mem (diagonal limit) D)
    (r : Represents D (Lists L F) A) {Z : Bool → Obj height.{u}} (p : Division F L Z) :
    ∃ X, NontrivialDegreeSplitting limit A X ∧ ∀ i, Represents D (Lists (Z i) F) (X i) := by
  choose X x _ _ using fun i => list_representative (p.2.1 i) f n m w
  have t := (x false).join limit (x true)
  have q : Represents D (Lists L F) (join limit (X false) (X true)) :=
    ⟨t.1, t.2.1, (lists_union p.1 F).trans limit t.2.2⟩
  have e := r.unique limit n m w q
  refine ⟨X, ⟨fun i => (x i).1, fun i => ⟨(join_factor limit i).trans e.2, ?_⟩, e⟩, x⟩
  intro y
  have u := (offers_iff limit n m w r.1 (x i).1).2
    ((add_lower limit r.2.1).1.trans (y.trans (le_join_right limit)))
  exact p.2.2 i (r.2.2.1.trans limit (u.trans limit (x i).2.2.2))

end OrdinalRecursion.Splitting.Friedman.Levels
