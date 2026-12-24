module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Cover
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Regular

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u

variable {β : Ordinal.{u}} {A : Obj β → Prop}

/-- Under Σ₁-Collection, if the projectum is β then every β-r.e. set is regular. -/
theorem regular_of_full_projectum (h : IsSuccLimit β) (hc : sigmaOneCof β = β)
    (hp : projectum β = β) (n : Native1 Mem A) : RegularSet A := by
  have c := (collection_iff h).2 hc
  obtain ⟨j, nj, inj, cut⟩ := projectum_embedding h
  have r : Native1 Mem (Cover.RangeOn j A) :=
    ((n.apply .last).conj (nj.apply .last (Term.coord 0).lift)).ex
  intro P
  obtain ⟨B, m⟩ := directImage_exists h c nj P
  obtain ⟨γ, a, b⟩ := internal_bound h B
  obtain ⟨T, t⟩ := high_ordinal_trace h (a.trans_eq hp.symm) r
  have bound (x) (hx : Mem x P) : Cut γ (j x) := by
    obtain ⟨i, _, e⟩ := (cut_iff h (projectum_le h) _).1 (cut x)
    have l : Mem (j x) B := (m _).2 ⟨x, hx, rfl⟩
    rw [e] at l ⊢
    exact (cut_point h _).2 (b i l)
  have f : Native1 Mem (fun x => ∃ y, j x = y ∧ ¬ Mem y T) :=
    ((nj.apply (Term.coord 0).lift .last).conj (.matrix (.neg (.mem .last (.param T))))).ex
  apply trace_of_complement h (fun E m => c E m P) n f
  intro x hx
  have e : A x ↔ Mem (j x) T := by
    rw [← t]
    exact ⟨fun u => ⟨bound x hx, x, u, rfl⟩, fun ⟨_, y, hy, eq⟩ => inj eq ▸ hy⟩
  simpa using e

end OrdinalRecursion.Splitting
