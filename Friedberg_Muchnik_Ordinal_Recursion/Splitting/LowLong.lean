module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongDiagonal
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongJointTest
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongSetup

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}} {D : Obj β → Prop}

/-- When the Σ₁-cofinality is below the projectum and κ < θ, two β-r.e.
subsets of the projectum split the complete degree after adjoining the
half-jump to each. A joint reduction can test a common positive input. -/
theorem low_long_split (h : IsSuccLimit β) (low : sigmaOneCof β < projectum β)
    (t : kappa β < theta β) (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) :
    ∃ X : Bool → Obj β → Prop, (∀ i, Native1 Mem (X i)) ∧
      (∀ i y, X i y → Cut (projectum β) y) ∧
      NontrivialDegreeSplitting h (diagonal h) (fun i => join h D (X i)) ∧
      (∀ i, StrictlyBelow D (join h D (X i))) ∧
      ∃ L R, Strict3 Mem L ∧ Native2 Mem (fun x y => R x = y) ∧ JointTest (diagonal h) X L R := by
  obtain ⟨d⟩ := LowLong.machine h low t
  obtain ⟨L,R,f,v,q⟩ := d.exists_joint_test
  obtain ⟨s,g⟩ := split_of_projectum_rows h low n m wk (fun _ => d.solution.native _)
    f v q d.done_strict d.answers
  exact ⟨_,fun _ => d.solution.native _,fun _ => d.solution.below _,s,g,L,R,f,v,q⟩

end OrdinalRecursion.Splitting
