module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ExclusionAccuracy
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanRealization
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanCriterion
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanSmall

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order

universe u

/-- The ordinal invariants at the Friedman ordinal, the cofinal sequence
of constructible cardinals, and the characterization of its projectum level. -/
theorem calibration :
    sigmaOneCof height.{u} = ω ∧ projectumCof height.{u} = omegaOne ∧
    kappa height.{u} = omegaOne ∧ projectum height.{u} = alpha ∧ theta height.{u} = alpha ∧
    IsLeast {δ | CofinalInL δ alpha.{u}} omegaOne ∧
    InternalMap height.{u} omegaOne alpha alephL ∧ StrictMono alephL.{u} ∧
    (∀ μ < alpha.{u}, ∃ i < omegaOne, μ < alephL i) ∧
    (∀ X : ZFSet.{u}, HereditarilySmall X ↔ X ∈ S alpha) :=
  ⟨sigmaOneCof_eq, projectumCof_eq, kappa_eq, projectum_eq, theta_eq, cofinality_in_L,
    enumeration limit proper, alephL_mono, fun _ h => cofinal h, fun _ => hereditarilySmall_iff⟩

variable {J : Obj height.{u} → Obj height → Prop} {D : Obj height.{u}}

/-- Each unary test is placed at a row with correct dependencies where
a direct prohibition occurs exactly when that test accepts the whole row. -/
def TestRows (D : Obj height.{u}) (J : Obj height → Obj height → Prop) :=
  ∀ T, Native2 Mem T → ∃ r, Cut alpha r ∧ Correct (Forbidden D J) D r ∧
    (¬ Clear J (wholeRow r) ↔ Claim T (wholeRow r) (zeroObj limit))

theorem testRows_not_strict (s : DecisionStages J) (t : TestRows D J) :
    ¬ StrictPredicate Mem (Success (Forbidden D J)) := by
  intro n
  have g : StrictGraph Mem (fun P _ => Success (Forbidden D J) P) := n.apply (.coord 0)
  obtain ⟨T, m, eq⟩ := strict_claim g
  obtain ⟨r, c, q, e⟩ := t T m
  exact iff_not_self (((row_clear_iff s c q).symm.trans
    (eq (wholeRow r) (zeroObj limit))).trans e.symm)

/-- Verification of the exclusion argument from a schedule of direct
prohibitions with the test-row and origin rules. -/
theorem exclusion_of_schedule (s : DecisionStages J) (t : TestRows D J) (a : OriginRule D J) :
    Matrix (Forbidden D J) ∧ ¬ StrictPredicate Mem (Success (Forbidden D J)) ∧
      Exclusion (Forbidden D J) := by
  have f := propagated_matrix D s
  exact ⟨f, testRows_not_strict s t,
    exclusion_of_simultaneous f (propagated_prohibition D s) (simultaneous_of_origins s a)⟩

/-- Given the two prediction rules and a nontrivial splitting of the
complete degree, the constructed degree above the half-jump is join-irreducible. -/
theorem intermediate_of_schedule (s : DecisionStages J) (t : TestRows D J) (a : OriginRule D J)
    (split : ∃ X, NontrivialDegreeSplitting limit.{u} (diagonal limit) X) :
    ∃ H B : Obj height.{u} → Prop, Native1 Mem H ∧ Native1 Mem (fun x => ¬ H x) ∧
      Weak Mem (diagonal limit) H ∧ Native1 Mem B ∧ StrictlyBelow H B ∧
      StrictlyBelow B (diagonal limit) ∧
      ∀ X : Bool → Obj height → Prop, (∀ i, Native1 Mem (X i)) →
        SameDegree B (join limit (X false) (X true)) → ∃ i, SameDegree B (X i) := by
  obtain ⟨H, n, m, w, _⟩ := least_nonzero.{u}
  obtain ⟨f, b, e⟩ := exclusion_of_schedule s t a
  obtain ⟨A, r, _⟩ := f.realize
  obtain ⟨B, l⟩ := intermediate_of_exclusion f e b r n m w split
  exact ⟨H, B, n, m, w, l⟩

/-- The constructed matrix has no strict simultaneous decomposition. -/
theorem exclusion :
    ∃ F : Obj height.{u} → Prop, Matrix F ∧ ¬ StrictPredicate Mem (Success F) ∧ Exclusion F :=
  ⟨_,exclusion_of_schedule Visit.decisions Visit.test_rows Visit.origins⟩

/-- The conclusion at the Friedman ordinal uses only the splitting
of the complete degree at this ordinal. -/
theorem intermediate_of_complete_split
    (split : ∃ X, NontrivialDegreeSplitting limit.{u} (diagonal limit) X) :
    ∃ H B : Obj height.{u} → Prop, Native1 Mem H ∧ Native1 Mem (fun x => ¬ H x) ∧
      Weak Mem (diagonal limit) H ∧ Native1 Mem B ∧ StrictlyBelow H B ∧
      StrictlyBelow B (diagonal limit) ∧
      ∀ X : Bool → Obj height → Prop, (∀ i, Native1 Mem (X i)) →
        SameDegree B (join limit (X false) (X true)) → ∃ i, SameDegree B (X i) :=
  intermediate_of_schedule Visit.decisions Visit.test_rows Visit.origins split

end
end OrdinalRecursion.Splitting.Friedman
