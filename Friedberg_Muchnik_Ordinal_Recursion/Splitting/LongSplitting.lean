module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.SuccessorLabels
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.EdgeLabels
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ReportJoint
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriority
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Labels

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Report

theorem cases_of_long (h : IsSuccLimit β) (hc : sigmaOneCof β < β) (kt : kappa β < theta β) :
    Nonempty (OrderedLabels h) ∨ SuccessorData β (theta β) (kappa β) := by
  have p := proper_projectum h hc
  have w := omega0_le_of_isSuccLimit (kappa_limit h)
  rcases successor_or_limit h (theta_card h ((theta_le h (names h)).trans_lt p)) (w.trans_lt kt) le_rfl with ⟨μ, a⟩|t
  · rcases (a.greatest _ kt w (kappa_card h ((kappa_spec h).1.trans_lt p))).eq_or_lt with rfl|l
    · exact .inr a
    · exact .inl (successor_labels h hc kt a l)
  · obtain ⟨l⟩ := labels h hc kt t
    exact .inl ⟨l.ordered⟩

end Report

variable {D : Obj β → Prop}

theorem high_split_of_order (h : IsSuccLimit β) (pc : projectum β ≤ sigmaOneCof β)
    (hc : sigmaOneCof β < β) (l : Report.OrderedLabels h) (n : Native1 Mem D)
    (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D) :
    ∃ X, NontrivialDegreeSplitting h (diagonal h) X ∧ ∀ i, StrictlyBelow D (X i) :=
  Report.split h pc hc l.ballot l.complete n m wk

theorem split_above_of_projectum_le_cofinality (h : IsSuccLimit β)
    (pc : projectum β ≤ sigmaOneCof β) (hc : sigmaOneCof β < β)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D) :
    ∃ X, NontrivialDegreeSplitting h (diagonal h) X ∧ ∀ i, StrictlyBelow D (X i) := by
  rcases le_or_gt (theta β) (kappa β) with t|t
  · exact split_of_theta_le_kappa h t hc n m wk
  rcases Report.cases_of_long h hc t with l|a
  · exact high_split_of_order h pc hc (Classical.choice l) n m wk
  obtain ⟨L, c⟩ := Report.edge_labels h a
  exact Report.split h pc hc L c n m wk

/-- If β∗ ≤ cf_Σ₁(β) < β, adjoining the half-jump to each of two β-r.e.
sets gives a nontrivial splitting of the complete strong degree. Both factors
strictly exceed the half-jump. -/
theorem high_split (h : IsSuccLimit β)
    (pc : projectum β ≤ sigmaOneCof β) (hc : sigmaOneCof β < β)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D) :
    ∃ X : Bool → Obj β → Prop, (∀ i, Native1 Mem (X i)) ∧
      NontrivialDegreeSplitting h (diagonal h) (fun i => join h D (X i)) ∧
      ∀ i, StrictlyBelow D (join h D (X i)) := by
  obtain ⟨Y, y, b⟩ := split_above_of_projectum_le_cofinality h pc hc n m wk
  have g (i) : SameDegree (Y i) (join h D (Y i)) :=
    ⟨le_join_right h, (join_le_iff h).2 ⟨(b i).1, Strong.refl _ _⟩⟩
  exact ⟨Y, y.1, y.replace h ⟨Strong.refl _ _, Strong.refl _ _⟩
    (fun i => join_native h n (y.1 i)) g, fun i =>
    ⟨le_join_left h, fun a => (b i).2 ((g i).1.trans a)⟩⟩

end OrdinalRecursion.Splitting
