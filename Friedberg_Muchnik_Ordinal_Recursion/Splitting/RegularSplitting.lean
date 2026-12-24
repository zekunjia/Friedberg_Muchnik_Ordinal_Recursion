module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.HalfJump
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Disagreement
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ExecutionRun
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Representative
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Degrees
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FullProjectum

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

variable {A B : Obj β → Prop} {X : Bool → Obj β → Prop}

/-- Under Σ₁-Collection a regular β-r.e. set admits a β-r.e. partition such that
neither piece computes a prescribed nonrecursive β-r.e. set. -/
theorem regular_avoidance (h : IsSuccLimit β) (hc : sigmaOneCof β = β)
    (na : Native1 Mem A) (ar : RegularSet A)
    (nb : Native1 Mem B) (nr : ¬ Native1 Mem (fun x => ¬ B x)) :
    ∃ X, Partition A X ∧ ∀ i, ¬ Strong Mem B (X i) := by
  have c := (collection_iff h).mpr hc
  obtain ⟨C, nc, cr, bc⟩ := regular_representative h hc nb
  have nrc : ¬ Native1 Mem (fun x => ¬ C x) := by
    intro n
    have e := (degree_zero_iff_recursive h c).mpr ⟨nc, n⟩
    exact nr ((degree_zero_iff_recursive h c).mp (bc.trans e)).2
  obtain ⟨μ, _, le, R, f, stable, cover, pb, ub⟩ := Grouping.groups h hc
  obtain ⟨X, r, b, y, g⟩ := Avoid.run_exists h hc le stable na nc
  have z := g.avoids c ar cr nc nrc (le.trans (projectum_le h)) stable cover pb ub
  exact ⟨X, g.part, fun i l => z i (bc.2.trans l)⟩

/-- Under Σ₁-Collection a regular β-r.e. set admits a β-r.e. partition
realizing a nontrivial splitting of its degree exactly when it is nonrecursive. -/
theorem regular_realizes_splitting_iff (h : IsSuccLimit β) (hc : sigmaOneCof β = β)
    (na : Native1 Mem A) (ar : RegularSet A) :
    (∃ X, RealizesNontrivialSplitting h A X) ↔ ¬ Native1 Mem (fun x => ¬ A x) := by
  refine ⟨fun ⟨_, s⟩ => s.nonrecursive h hc, fun nr => ?_⟩
  obtain ⟨X, p, strict⟩ := regular_avoidance h hc na ar na nr
  obtain ⟨lo, eq⟩ := regular_partition h hc p ar
  exact ⟨X, p, p.native, fun i => ⟨(lo i).2, strict i⟩, eq.symm⟩

/-- If β∗ = β, a β-r.e. set admits a β-r.e. partition realizing a
nontrivial splitting of its degree exactly when it is nonrecursive. -/
theorem full_projectum_realizes_splitting_iff (h : IsSuccLimit β) (hp : projectum β = β)
    (na : Native1 Mem A) :
    (∃ X, RealizesNontrivialSplitting h A X) ↔ ¬ Native1 Mem (fun x => ¬ A x) := by
  have c : sigmaOneCof β = β := (sigmaOneCof_le h).eq_or_lt.resolve_right fun hc =>
    (proper_projectum h hc).ne hp
  exact regular_realizes_splitting_iff h c na (regular_of_full_projectum h c hp na)

/-- If Σ₁-cofinality is β, every nonzero β-r.e. strong degree splits into
two strictly smaller β-r.e. strong degrees. -/
theorem degree_splitting_iff (h : IsSuccLimit β) (hc : sigmaOneCof β = β)
    (na : Native1 Mem A) :
    (∃ X, NontrivialDegreeSplitting h A X) ↔ ¬ Strong Mem A (fun _ => False) := by
  refine ⟨fun ⟨_, d⟩ => d.nonzero h, fun nz => ?_⟩
  obtain ⟨B, nb, br, e⟩ := regular_representative h hc na
  have nr : ¬ Native1 Mem (fun x => ¬ B x) := by
    intro n
    exact nz (e.1.trans ((degree_zero_iff_recursive h ((collection_iff h).mpr hc)).mpr ⟨nb, n⟩).1)
  obtain ⟨X, f⟩ := (regular_realizes_splitting_iff h hc nb br).mpr nr
  exact (nontrivial_splitting_iff_exists_representative h A).mpr ⟨B, X, nb, e, f⟩

theorem complete_degree_splits_of_collection (h : IsSuccLimit β) (hc : sigmaOneCof β = β) :
    ∃ X, NontrivialDegreeSplitting h (diagonal h) X := by
  apply (degree_splitting_iff h hc (diagonal_native h)).mpr
  exact fun z => diagonal_nonrecursive h ((degree_zero_iff_recursive h
    ((collection_iff h).mpr hc)).mp ⟨z, empty_le h⟩).2

/-- Under Σ₁-Collection a β-r.e. partition of the diagonal can realize a
nontrivial splitting of its degree exactly when β∗ = β. Some representative
of the complete degree always admits such a partition. -/
theorem diagonal_splitting_of_collection (h : IsSuccLimit β) (hc : sigmaOneCof β = β) :
    ((∃ X, RealizesNontrivialSplitting h (diagonal h) X) ↔ projectum β = β) ∧
      ∃ B X, Native1 Mem B ∧ SameDegree (diagonal h) B ∧ RealizesNontrivialSplitting h B X := by
  refine ⟨⟨fun f => (necessary_of_diagonal_realizes_splitting h f).resolve_left hc.not_lt,
      fun hp => ?_⟩,
    (nontrivial_splitting_iff_exists_representative h _).mp
      (complete_degree_splits_of_collection h hc)⟩
  exact (full_projectum_realizes_splitting_iff h hp (diagonal_native h)).mpr (diagonal_nonrecursive h)

end OrdinalRecursion.Splitting
