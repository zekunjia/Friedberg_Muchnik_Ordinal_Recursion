module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.WindowsExist
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.StrictEnumeration
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ProjectumDelay
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PriorityDisagreement
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Prescribed
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularSplitting
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.OmegaEnumeration
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Rows

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

variable {D : Obj β → Prop}

/-- A splitting above the half-jump for a priority sequence of length κ. -/
theorem split_of_priorities (h : IsSuccLimit β) (t : theta β ≤ kappa β)
    (b : kappa β ≤ sigmaOneCof β)
    (hc : sigmaOneCof β < β) (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) :
    ∃ X, DegreeSplit h (diagonal h) X ∧ ∀ i, StrictlyBelow D (X i) := by
  obtain ⟨B⟩ := Priority.windows_exist h t
  have r := (StrictEnumeration.repeated_minimum h).1.2
  rw [max_eq_left t] at r
  obtain ⟨E, a, g, f, y⟩ := r
  have e : Priority.ListCodes E := ⟨a, g, f, y⟩
  rcases le_or_gt (projectum β) (sigmaOneCof β) with pc|low
  · obtain ⟨ℓ, g⟩ := Priority.delay h pc hc
    obtain ⟨d⟩ := Priority.run_exists h b B t (point h hc) e g
    exact ⟨_, split_of_cofinality_rows h hc pc n m wk (fun _ => d.lag.works d.R d.cert.rejection _)
      d.issue_strict d.recovery d.finished_strict d.answers⟩
  · obtain ⟨ℓ, g⟩ := Priority.projectum_delay h low
    obtain ⟨d⟩ := Priority.run_exists h b B t _ e g
    obtain ⟨P, t⟩ := presentation h low.le
    refine ⟨_, split_of_positive_rows h n m wk (fun _ => d.lag.works d.R d.cert.rejection _)
      d.issue_strict d.recovery (encode_failure h t.native t.total ?_ d.finished_strict) d.answers⟩
    intro z
    obtain ⟨i, q⟩ := t.list.onto z
    exact ⟨i, t.list.domain _ _ q, q⟩

/-- At proper Σ₁-cofinality, if θ ≤ κ ≤ cf_Σ₁(β), the universal diagonal
has a full strict split with both pieces strictly above the half-jump. -/
theorem diagonal_priority_split (h : IsSuccLimit β) (t : theta β ≤ kappa β)
    (b : kappa β ≤ sigmaOneCof β) (hc : sigmaOneCof β < β) :
    ∃ D X, Native1 Mem D ∧ Native1 Mem (fun x => ¬ D x) ∧ Weak Mem (diagonal h) D ∧
      FullSplit h (diagonal h) X ∧ ∀ i, StrictlyBelow D (X i) := by
  obtain ⟨D, n, m, wk, _⟩ := exists_half_jump h hc
  obtain ⟨Y, d, g⟩ := split_of_priorities h t b hc n m wk
  obtain ⟨X, s, v⟩ := prescribe_diagonal_split h wk d g
  exact ⟨D, X, n, m, wk, s, fun i => (v i).2⟩

theorem splitting_of_priorities (h : IsSuccLimit β) (t : theta β ≤ kappa β)
    (b : kappa β ≤ sigmaOneCof β) :
    (∃ X, DegreeSplit h (diagonal h) X) ∧
    ((∃ X, FullSplit h (diagonal h) X) ↔ sigmaOneCof β < β ∨ projectum β = β) := by
  rcases (sigmaOneCof_le h).eq_or_lt with e|hc
  · exact ⟨complete_degree_splits_of_collection h e,
      (diagonal_splitting_of_collection h e).1.trans (or_iff_right e.not_lt).symm⟩
  obtain ⟨_, X, _, _, _, s, _⟩ := diagonal_priority_split h t b hc
  exact ⟨⟨X, s.2⟩, diagonal_split_necessary h, fun _ => ⟨X, s⟩⟩

/-- A total strict Σ₂ listing on ω suffices for splitting above the half-jump. -/
theorem split_of_omega_listing (h : IsSuccLimit β) (r : StrictEnumeration.Repeated β ω)
    (hc : sigmaOneCof β < β) (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) :
    ∃ X, DegreeSplit h (diagonal h) X ∧ ∀ i, StrictlyBelow D (X i) := by
  obtain ⟨k, t⟩ := (StrictEnumeration.omega_iff h).mp r
  have le := omega0_le_of_isSuccLimit (sigmaOneCof_limit h)
  exact split_of_priorities h (t.trans k.symm).le (k.le.trans le) hc n m wk

/-- If β∗ = ω and cf_Σ₁(β) < β, the complete strong degree splits into
two β-r.e. degrees strictly above the half-jump. -/
theorem projectum_omega_split (h : IsSuccLimit β) (p : projectum β = ω)
    (hc : sigmaOneCof β < β) (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) :
    ∃ X, DegreeSplit h (diagonal h) X ∧ ∀ i, StrictlyBelow D (X i) := by
  obtain ⟨E, a, b, f, y⟩ := OmegaRun.enumeration h p
  exact split_of_omega_listing h ⟨E, a, b, f, y⟩ hc n m wk

/-- At projectum ω and proper Σ₁-cofinality, the universal diagonal
itself admits a full strict split with both pieces above the half-jump. -/
theorem projectum_omega_diagonal_split (h : IsSuccLimit β) (p : projectum β = ω)
    (hc : sigmaOneCof β < β) :
    ∃ D X, Native1 Mem D ∧ Native1 Mem (fun x => ¬ D x) ∧ Weak Mem (diagonal h) D ∧
      FullSplit h (diagonal h) X ∧ ∀ i, StrictlyBelow D (X i) := by
  obtain ⟨D, n, m, wk, _⟩ := exists_half_jump h hc
  obtain ⟨Y, d, b⟩ := projectum_omega_split h p hc n m wk
  obtain ⟨X, s, v⟩ := prescribe_diagonal_split h wk d b
  exact ⟨D, X, n, m, wk, s, fun i => (v i).2⟩

theorem complete_degree_splits_of_projectum_omega (h : IsSuccLimit β) (p : projectum β = ω) :
    ∃ X, DegreeSplit h (diagonal h) X := by
  rcases (sigmaOneCof_le h).eq_or_lt with eq | hc
  · exact complete_degree_splits_of_collection h eq
  · obtain ⟨_, X, _, _, _, s, _⟩ := projectum_omega_diagonal_split h p hc
    exact ⟨X, s.2⟩

theorem diagonal_split_iff_of_projectum_omega (h : IsSuccLimit β) (p : projectum β = ω) :
    (∃ X, FullSplit h (diagonal h) X) ↔ sigmaOneCof β < β ∨ projectum β = β := by
  refine ⟨diagonal_split_necessary h, ?_⟩
  rintro (hc | e)
  · obtain ⟨_, X, _, _, _, s, _⟩ := projectum_omega_diagonal_split h p hc
    exact ⟨X, s⟩
  · exact (full_projectum_splitting_iff h e (diagonal_native h)).mpr (diagonal_nonrecursive h)

end OrdinalRecursion.Splitting
