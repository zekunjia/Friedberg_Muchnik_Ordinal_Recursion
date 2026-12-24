module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityJointTest
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ProjectumOmega

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}} {D : Obj β → Prop}

/-- If the Σ₁-cofinality is below the projectum and θ ≤ κ, two β-r.e. subsets
of the projectum give a split above the half-jump. The same support can be
tested for inclusion in both sets in the joint reduction. -/
theorem low_priority_split (h : IsSuccLimit β) (low : sigmaOneCof β < projectum β)
    (t : theta β ≤ kappa β) (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) :
    ∃ X : Bool → Obj β → Prop, (∀ i, Native1 Mem (X i)) ∧
      (∀ i y, X i y → Cut (projectum β) y) ∧
      NontrivialDegreeSplitting h (diagonal h) (fun i => join h D (X i)) ∧
      (∀ i, StrictlyBelow D (join h D (X i))) ∧
      ∃ L R, Strict3 Mem L ∧ Native2 Mem (fun x y => R x = y) ∧ JointTest (diagonal h) X L R := by
  obtain ⟨d⟩ := LowPriority.setup h low t
  obtain ⟨s,f⟩ := d.split n m wk
  exact ⟨_,fun _ => d.solution.native _,fun _ => d.solution.below _,s,f,_,_,
    d.test_strict,LowPriority.Setup.region_native,d.joint⟩

/-- When θ ≤ κ and cf_Σ₁(β) < β, the complete degree has a nontrivial
splitting with both factors strictly above the half-jump. -/
theorem split_of_theta_le_kappa (h : IsSuccLimit β) (t : theta β ≤ kappa β)
    (hc : sigmaOneCof β < β) (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) :
    ∃ X, NontrivialDegreeSplitting h (diagonal h) X ∧ ∀ i, StrictlyBelow D (X i) := by
  rcases le_or_gt (kappa β) (sigmaOneCof β) with c|c
  · exact split_of_priorities h t c hc n m wk
  obtain ⟨X,_,_,s,g,_⟩ := low_priority_split h (c.trans_le (kappa_spec h).1) t n m wk
  exact ⟨_,s,g⟩

theorem diagonal_realizes_splitting_of_theta_le_kappa (h : IsSuccLimit β) (t : theta β ≤ kappa β)
    (hc : sigmaOneCof β < β) :
    ∃ D X, Native1 Mem D ∧ Native1 Mem (fun x => ¬ D x) ∧ Weak Mem (diagonal h) D ∧
      RealizesNontrivialSplitting h (diagonal h) X ∧ ∀ i, StrictlyBelow D (X i) := by
  obtain ⟨D,n,m,wk,_⟩ := exists_half_jump h hc
  obtain ⟨Y,d,g⟩ := split_of_theta_le_kappa h t hc n m wk
  obtain ⟨X,s,v⟩ := realize_splitting_on_diagonal h wk d g
  exact ⟨D,X,n,m,wk,s,fun i => (v i).2⟩

theorem splitting_of_theta_le_kappa (h : IsSuccLimit β) (t : theta β ≤ kappa β) :
    (∃ X, NontrivialDegreeSplitting h (diagonal h) X) ∧
    ((∃ X, RealizesNontrivialSplitting h (diagonal h) X) ↔ sigmaOneCof β < β ∨ projectum β = β) := by
  rcases (sigmaOneCof_le h).eq_or_lt with e|hc
  · exact ⟨complete_degree_splits_of_collection h e,
      (diagonal_splitting_of_collection h e).1.trans (or_iff_right e.not_lt).symm⟩
  obtain ⟨_,X,_,_,_,s,_⟩ := diagonal_realizes_splitting_of_theta_le_kappa h t hc
  exact ⟨⟨X,s.2⟩,necessary_of_diagonal_realizes_splitting h,fun _ => ⟨X,s⟩⟩

end OrdinalRecursion.Splitting
