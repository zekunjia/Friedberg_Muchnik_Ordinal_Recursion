module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalBound
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Positive

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical

open Ordinal Order Eval Pairing
open scoped Computability

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} (e : Enumeration h)
  {X Y : Obj β → Prop} {A B R Q : ℕ → Prop}

theorem CE.mono (p : CE A B) (m : oracle A ≤ᵀ oracle Q) : CE Q B := by
  obtain ⟨f, c, a⟩ := p
  refine ⟨f, c.subst (fun g u => ?_), a⟩
  obtain rfl := Set.mem_singleton_iff.mp u
  exact total_iff.mp m

theorem query_numbers : Query h Y A ↔ Test Mem (Numbers h A) Y := by
  constructor
  · rintro ⟨F, f, t⟩
    refine ⟨fun x U V => Cut ω x ∧ F x U V,
      (SigmaOne.matrix (Bounded.cut h (omega0_le_of_isSuccLimit h) (.coord 0))).conj f, fun x => ?_⟩
    constructor
    · rintro ⟨i, rfl, a⟩
      obtain ⟨U, V, b, k⟩ := (t i).mp a
      exact ⟨_, _, ⟨cut_tag h _, b⟩, k⟩
    · rintro ⟨U, V, ⟨c, b⟩, k⟩
      obtain ⟨i, rfl⟩ := (number_iff h).mp c
      exact ⟨i, rfl, (t i).mpr ⟨_, _, b, k⟩⟩
  · rintro ⟨F, f, t⟩
    exact ⟨F, f, fun i => (numbers_tag h).symm.trans (t (tag h i))⟩

include e
theorem strict_iff_ce (r : Oracle h R) (j : Jump R Q) (n : Native1 Mem X)
    (m : Native1 Mem (fun x => ¬ X x)) (w : Weak Mem (diagonal h) X) :
    StrictPredicate Mem (Numbers h A) ↔ CE Q A := by
  have a := half_equiv e r j n m w
  constructor
  · exact fun s => ((query_iff_ce e r).mp (query_numbers.mpr (test_of_strict h w s))).mono a.1
  · exact fun c => strict_of_test h n m (query_numbers.mp ((query_iff_ce e r).mpr (c.mono a.2)))

theorem complement_query (b : ω < β) (s : StrictPredicate Mem (Numbers h A)) :
    Query h (diagonal h) (fun i => ¬ A i) := by
  obtain ⟨F, f, t⟩ := s.rejection h
  let G := fun x i => ∃ y, At h e.E i y ∧ F x y
  have g : Native2 Mem G := by
    have c (i : Fin 2) := (@Term.coord (Obj β) 2 i).lift
    exact ((e.graph.apply (c 1) .last).conj (f.apply (c 0) .last)).ex
  obtain ⟨k, u⟩ := diagonal_tag h g.pack_pairs
  have a (x i : Obj β) : G x i ↔ diagonal h (pair k (pair x i)) := by
    rw [← u]
    constructor
    · exact fun v => ⟨_, _, rfl, v⟩
    · rintro ⟨y, j, eq, v⟩
      obtain ⟨rfl, rfl⟩ := pair_eq.mp eq
      exact v
  let P := fun x => tagSupport k (tagSupport x (point h b))
  let V := (ops h).empty
  refine ⟨fun x U N => U = P x ∧ N = V, ?_, fun i => ?_⟩
  · have c := @Term.coord (Obj β) 3
    have d := simple_binary tagCode (c 0).simple (Term.param (point h b)).simple
    exact .matrix (((c 1).simple.eq (simple_tagSupport k d)).conj (Bounded.eq (c 2) (.param V)))
  · dsimp only
    rw [← numbers_tag h (n := i) (A := A), t]
    constructor
    · intro no
      refine ⟨_, _, ⟨rfl, rfl⟩, ?_, fun x v => ((ops h).empty_spec x v).elim⟩
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_tagSupport.mp hz
      obtain ⟨y, hy, rfl⟩ := mem_tagSupport.mp hx
      obtain ⟨j, rfl⟩ := (number_iff h).mp hy
      exact (a _ _).mp ⟨_, (at_tag h e j _).mpr rfl, not_not.mp fun w => no ⟨_, w⟩⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, p, _⟩ ⟨x, no⟩
      have z : Mem (pair (tag h i) (tag h (e.E.symm x))) (tagSupport (tag h i) (point h b)) :=
        mem_tagSupport.mpr ⟨_, cut_tag h (e.E.symm x), rfl⟩
      obtain ⟨y, d, u⟩ := (a _ _).mpr (p _ (mem_tagSupport.mpr ⟨_, z, rfl⟩))
      obtain rfl := (at_tag h e _ _).mp d
      exact no (by simpa using u)

/-- The universal diagonal gives a representative of the second jump.
A single positive support decides the complement of any strict Σ₂
predicate of natural numbers. -/
theorem top_jump (r : Oracle h R) (j : Jump R Q) (b : ω < β)
    (n : Native1 Mem X) (m : Native1 Mem (fun x => ¬ X x)) (w : Weak Mem (diagonal h) X) :
    Jump Q (Negative e R (diagonal h)) := by
  refine ⟨(native_range e r j (diagonal_native h)).1, fun A c => ?_⟩
  have s := (strict_iff_ce e r j n m w).mpr c
  have g : CE (Z e R (diagonal h)) A :=
    c.mono ((half_equiv e r j n m w).2.trans ((strong_iff e r).mp (diagonal_complete h n)))
  exact (((query_iff_ce e r).mpr g).semi e r).decide ((complement_query e b s).semi e r)
    |>.trans (negative_equiv e _ _).2

end OrdinalRecursion.Splitting.Numerical
