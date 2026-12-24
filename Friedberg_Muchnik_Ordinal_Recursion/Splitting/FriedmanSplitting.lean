module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.BalanceComplete
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanVerification
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Prescribed

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman

universe u

/-- At the Friedman ordinal a β-r.e. partition of the universal diagonal
realizes a nontrivial splitting of the complete degree with both parts
strictly above the half-jump. -/
theorem diagonal_realizes_splitting :
    ∃ H : Obj height.{u} → Prop, ∃ X, Native1 Mem H ∧ Native1 Mem (fun x => ¬ H x) ∧
      Weak Mem (diagonal limit) H ∧ RealizesNontrivialSplitting limit (diagonal limit) X ∧
      ∀ i, StrictlyBelow H (X i) := by
  obtain ⟨H,n,m,w,_⟩ := least_nonzero.{u}
  obtain ⟨Y,d,q⟩ := Balance.split n m w
  obtain ⟨X,p,g⟩ := realize_splitting_on_diagonal limit w d q
  exact ⟨H,X,n,m,w,p,fun i => (g i).2⟩

/-- At the Friedman ordinal some enumerable strong degree strictly
between the half-jump and the complete degree is join-irreducible
among all enumerable strong degrees. -/
theorem intermediate :
    ∃ H B : Obj height.{u} → Prop, Native1 Mem H ∧ Native1 Mem (fun x => ¬ H x) ∧
      Weak Mem (diagonal limit) H ∧ Native1 Mem B ∧ StrictlyBelow H B ∧
      StrictlyBelow B (diagonal limit) ∧
      ∀ X : Bool → Obj height → Prop, (∀ i, Native1 Mem (X i)) →
        SameDegree B (join limit (X false) (X true)) → ∃ i, SameDegree B (X i) := by
  obtain ⟨_,X,_,_,_,p,_⟩ := diagonal_realizes_splitting.{u}
  exact intermediate_of_complete_split ⟨X,p.2⟩

end OrdinalRecursion.Splitting.Friedman
