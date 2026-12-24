module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanComparison
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.HalfJump
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Criteria
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanSupport

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order

universe u

theorem test_trans {β : Ordinal.{u}} {A B C : Obj β → Prop}
    (t : Test Mem A B) (r : Strong Mem B C) : Test Mem A C := by
  obtain ⟨P, p, i⟩ := t
  obtain ⟨Q, q, j⟩ := r
  refine ⟨fun x U V => ∃ a b, P x a b ∧ Q a b U V, ?_, fun x => ?_⟩
  · have c := @Term.coord (Obj β) 3
    have a := (Term.last (v := coords (α := Obj β) 3)).lift
    exact ((p.apply (c 0).lift.lift a .last).conj
      (q.apply a .last (c 1).lift.lift (c 2).lift.lift)).ex.ex
  · rw [i]
    constructor
    · rintro ⟨a, b, h, e⟩
      obtain ⟨U, V, l, g⟩ := (j a b).mp e
      exact ⟨U, V, ⟨a, b, h, l⟩, g⟩
    · rintro ⟨U, V, ⟨a, b, h, l⟩, g⟩
      exact ⟨a, b, h, (j a b).mpr ⟨U, V, l, g⟩⟩

variable {A B D : Obj height.{u} → Prop} {X : Bool → Obj height.{u} → Prop}

/-- Every enumerable set of nonzero strong degree at the Friedman ordinal
weakly computes every enumerable set. -/
theorem nonzero_complete (n : Native1 Mem A) (z : ¬ Strong Mem A (fun _ => False))
    (m : Native1 Mem B) : Weak Mem B A := by
  obtain ⟨Y, y, d, g, r⟩ := nonzero_image n z
  obtain ⟨p, q⟩ := noninternal_complete y d g m
  exact ⟨test_trans p r, test_trans q r⟩

theorem weak_alternative (n : Native1 Mem A) :
    Strong Mem A (fun _ => False) ∨
      Weak Mem (fun z => ∃ e x, z = Eval.pair e x ∧ sectionAt limit e x) A :=
  or_iff_not_imp_left.mpr fun z => nonzero_complete n z (sectionAt_native limit).pack_pairs

theorem recursive_below_nonzero (n : Native1 Mem A) (z : ¬ Strong Mem A (fun _ => False))
    (d : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) : Strong Mem D A := by
  have w := nonzero_complete n z (diagonal_native limit)
  exact Separate.strong (ops limit)
    ⟨test_of_strict limit w (strict_positive m), test_of_strict limit w (strict_negative d)⟩

/-- At the Friedman ordinal both factors of a nontrivial degree splitting
are strictly above every recursive set in the strong degrees. -/
theorem split_above (s : NontrivialDegreeSplitting limit A X)
    (d : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (i : Bool) :
    StrictlyBelow D (X i) := by
  have low (j : Bool) : Strong Mem D (X j) :=
    recursive_below_nonzero (s.1 j) (fun zero => s.incomparable limit j
      (zero.trans (empty_le limit))) d m
  exact ⟨low i, fun e => s.incomparable limit i (e.trans (low (!i)))⟩

/-- At the Friedman ordinal the least nonzero enumerable strong degree
is strictly below the complete degree and is join-irreducible. -/
theorem least_nonzero :
    ∃ D : Obj height.{u} → Prop, Native1 Mem D ∧ Native1 Mem (fun x => ¬ D x) ∧
      Weak Mem (diagonal limit) D ∧ StrictlyBelow (fun _ => False) D ∧
      StrictlyBelow D (diagonal limit) ∧
      (∀ A, Native1 Mem A → ¬ Strong Mem A (fun _ => False) → Strong Mem D A) ∧
      ¬ ∃ X, NontrivialDegreeSplitting limit D X := by
  have hc := sigmaOneCof_eq.{u}.trans_lt (omega_lt_alpha.trans proper)
  obtain ⟨D, n, m, w, a, b, _⟩ := exists_half_jump limit hc
  refine ⟨D, n, m, w, a, b, fun _ p q => recursive_below_nonzero p q n m, ?_⟩
  rintro ⟨X, s⟩
  exact (split_above s n m false).2 (s.2.1 false).1

end
end OrdinalRecursion.Splitting.Friedman
