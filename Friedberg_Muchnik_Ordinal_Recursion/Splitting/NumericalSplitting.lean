module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalRange
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Criteria
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RelativeSplitting

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical

open Ordinal Order
open scoped Computability

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} (e : Enumeration h)
  {R J S P Q : ℕ → Prop} {D X Y : Obj β → Prop}

theorem realize_between (r : Oracle h R) (j : Jump R J) (c : sigmaOneCof β < β)
    (d : oracle (Z e R D) ≡ᵀ oracle J) (x : oracle (Z e R X) ≡ᵀ oracle S)
    (a : CE J P) (b : oracle J ≤ᵀ oracle P) (l : ¬ oracle P ≤ᵀ oracle J)
    (y : oracle P ≤ᵀ oracle S) (u : ¬ oracle S ≤ᵀ oracle P) :
    ∃ A, Native1 Mem (Numbers h A) ∧ StrictlyBelow D (Numbers h A) ∧
      StrictlyBelow (Numbers h A) X ∧ oracle (Z e R (Numbers h A)) ≡ᵀ oracle P := by
  obtain ⟨A, n, v, _, k⟩ := interval_native e r j c d a b
  exact ⟨A, n, ⟨v, fun w => l (k.2.trans (((strong_iff e r).mp w).trans d.1))⟩,
    ⟨(strong_iff e r).mpr (k.1.trans (y.trans x.2)),
      fun w => u (x.2.trans (((strong_iff e r).mp w).trans k.1))⟩, k⟩

theorem transfer (r : Oracle h R) (j : Jump R J) (c : sigmaOneCof β < β)
    (d : oracle (Z e R D) ≡ᵀ oracle J) (x : oracle (Z e R X) ≡ᵀ oracle S)
    (a : CE J P) (b : CE J Q) (l : oracle J ≤ᵀ oracle P) (k : oracle J ≤ᵀ oracle Q)
    (y : ¬ oracle P ≤ᵀ oracle J) (z : ¬ oracle Q ≤ᵀ oracle J)
    (u : ¬ oracle S ≤ᵀ oracle P) (v : ¬ oracle S ≤ᵀ oracle Q)
    (w : oracle S ≡ᵀ oracle (merge P Q)) :
    ∃ A : Bool → ℕ → Prop, NontrivialDegreeSplitting h X (fun i => Numbers h (A i)) ∧
      ∀ i, StrictlyBelow D (Numbers h (A i)) := by
  obtain ⟨A, n, t, s, p⟩ := realize_between e r j c d x a l y ((merge_left _ _).trans w.2) u
  obtain ⟨B, m, f, g, q⟩ := realize_between e r j c d x b k z ((merge_right _ _).trans w.2) v
  refine ⟨fun i => if i then B else A, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    cases i
    · exact n
    · exact m
  · intro i
    cases i
    · exact s
    · exact g
  · change SameDegree X (join h (Numbers h A) (Numbers h B))
    have o := join_equiv e (X := Numbers h A) (Y := Numbers h B) r
    exact ⟨(strong_iff e r).mpr (x.1.trans (w.1.trans
      ((merge_le (p.2.trans (merge_left _ _)) (q.2.trans (merge_right _ _))).trans o.2))),
      (join_le_iff h).mpr ⟨s.1, g.1⟩⟩
  · intro i
    cases i
    · exact t
    · exact f

/-- When the projectum and the Σ₁-cofinality are ω below β, every β-r.e.
strong degree strictly above the half-jump splits into two strictly smaller
β-r.e. strong degrees, both strictly above the half-jump. Both parts have
representatives contained in ω. -/
theorem above_half (h : IsSuccLimit β) (p : projectum β = ω) (c : sigmaOneCof β = ω)
    (b : ω < β) (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (w : Weak Mem (diagonal h) D) (a : Native1 Mem X) (l : StrictlyBelow D X) :
    ∃ A : Bool → ℕ → Prop, NontrivialDegreeSplitting h X (fun i => Numbers h (A i)) ∧
      ∀ i, StrictlyBelow D (Numbers h (A i)) := by
  obtain ⟨e⟩ := enumeration h p c
  obtain ⟨R, r⟩ := exists_oracle h e
  have j := half_jump e r n m w
  have d := negative_equiv e R D
  obtain ⟨f, g⟩ := native_range e r j a
  obtain ⟨P, Q, y, z, i, k, u, v, s, t, o⟩ := Routing.split e r j.above _ f
    (d.1.trans (((strong_iff e r).mp l.1).trans g.2)) (fun bad =>
      l.2 ((strong_iff e r).mpr (g.2.trans (bad.trans d.1))))
  exact transfer e r j (c.trans_lt b) d.symm g.symm y z i k u v s t o

end OrdinalRecursion.Splitting.Numerical
