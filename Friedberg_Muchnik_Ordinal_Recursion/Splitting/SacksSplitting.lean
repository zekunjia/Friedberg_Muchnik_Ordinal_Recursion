module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLong
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LongSplitting

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

variable {D : Obj β → Prop}

/-- If the Σ₁-cofinality is below the projectum, the two β-r.e. sets
used with the half-jump are subsets of the projectum. Joint recovery
uses the same positive question on the two sets. -/
theorem low_split (h : IsSuccLimit β) (low : sigmaOneCof β < projectum β)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D) :
    ∃ X : Bool → Obj β → Prop, (∀ i, Native1 Mem (X i)) ∧
      (∀ i y, X i y → Cut (projectum β) y) ∧
      DegreeSplit h (diagonal h) (fun i => join h D (X i)) ∧
      (∀ i, StrictlyBelow D (join h D (X i))) ∧
      ∃ L R, Strict3 Mem L ∧ Native2 Mem (fun x y => R x = y) ∧ JointTest (diagonal h) X L R := by
  rcases le_or_gt (theta β) (kappa β) with t|t
  · exact low_priority_split h low t n m wk
  exact low_long_split h low t n m wk

/-- If the Σ₁-cofinality of β is less than β, the complete strong
degree splits into two strictly smaller β-r.e. degrees, both strictly
above the half-jump. -/
theorem split_above_half_jump (h : IsSuccLimit β) (hc : sigmaOneCof β < β)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D) :
    ∃ X, DegreeSplit h (diagonal h) X ∧ ∀ i, StrictlyBelow D (X i) := by
  rcases lt_or_ge (sigmaOneCof β) (projectum β) with a|a
  · obtain ⟨_,_,_,d,v,_⟩ := low_split h a n m wk
    exact ⟨_,d,v⟩
  exact split_above_of_projectum_le_cofinality h a hc n m wk

/-- The two degrees above the half-jump can be realized on disjoint
β-r.e. pieces of the universal diagonal. -/
theorem diagonal_split_above_half_jump (h : IsSuccLimit β) (hc : sigmaOneCof β < β) :
    ∃ D X, Native1 Mem D ∧ Native1 Mem (fun x => ¬ D x) ∧ Weak Mem (diagonal h) D ∧
      FullSplit h (diagonal h) X ∧ ∀ i, StrictlyBelow D (X i) := by
  obtain ⟨D,n,m,wk,_⟩ := exists_half_jump h hc
  obtain ⟨Y,d,g⟩ := split_above_half_jump h hc n m wk
  obtain ⟨X,s,v⟩ := prescribe_diagonal_split h wk d g
  exact ⟨D,X,n,m,wk,s,fun i => (v i).2⟩

/-- At every nonzero limit ordinal, the complete strong β-r.e. degree
is the join of two strictly smaller β-r.e. degrees. -/
theorem complete_degree_splits (h : IsSuccLimit β) :
    ∃ X, DegreeSplit h (diagonal h) X := by
  rcases (sigmaOneCof_le h).eq_or_lt with e|hc
  · exact complete_degree_splits_of_collection h e
  obtain ⟨D,n,m,wk,_⟩ := exists_half_jump h hc
  obtain ⟨X,s,_⟩ := split_above_half_jump h hc n m wk
  exact ⟨X,s⟩

/-- The universal diagonal admits a full strict split exactly when
the Σ₁-cofinality is less than β or the projectum is β. -/
theorem diagonal_split_iff (h : IsSuccLimit β) :
    (∃ X, FullSplit h (diagonal h) X) ↔ sigmaOneCof β < β ∨ projectum β = β := by
  rcases (sigmaOneCof_le h).eq_or_lt with e|hc
  · exact (diagonal_splitting_of_collection h e).1.trans (or_iff_right e.not_lt).symm
  obtain ⟨_,X,_,_,_,s,_⟩ := diagonal_split_above_half_jump h hc
  exact ⟨diagonal_split_necessary h,fun _ => ⟨X,s⟩⟩

end OrdinalRecursion.Splitting
