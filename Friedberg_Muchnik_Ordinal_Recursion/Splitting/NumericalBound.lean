module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalJoin
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Diagonal

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical

open Ordinal Order Eval Pairing
open scoped Computability

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} (e : Enumeration h)
  {X Y : Obj β → Prop} {A B R Q : ℕ → Prop}

/-- A representative of the Turing jump degree of R, specified by
completeness among the sets c.e. relative to R. -/
structure Jump (R J : ℕ → Prop) : Prop where
  ce : CE R J
  complete : ∀ A, CE R A → oracle A ≤ᵀ oracle J

theorem Jump.above (j : Jump R Q) : oracle R ≤ᵀ oracle Q :=
  j.complete R (semi_of_le TuringReducible.rfl).ce

theorem Jump.unique (u : Jump R A) (v : Jump R B) : oracle A ≡ᵀ oracle B :=
  ⟨v.complete _ u.ce, u.complete _ v.ce⟩

theorem Semi.merge (u : Semi Q A) (v : Semi Q B) : Semi Q (merge A B) := by
  obtain ⟨f, p, t⟩ := u
  obtain ⟨g, q, s⟩ := v
  have k : Total Q (fun i => Nat.pair (Nat.unpair (Nat.unpair i).1).2 (Nat.unpair i).2) :=
    (Total.right.comp Total.left).pair Total.right
  refine ⟨_, (Total.left.comp Total.left).branch (p.comp k) (q.comp k), fun i => ?_⟩
  simp only [Nat.unpair_pair, Numerical.merge]
  split
  · next a => simpa only [a, ite_true] using t (Nat.unpair i).2
  · next a => simpa only [a, ite_eq_right] using s (Nat.unpair i).2

theorem negative_semi (r : Oracle h R) (a : oracle R ≤ᵀ oracle Q)
    (b : oracle (fun i => X (e.E i)) ≤ᵀ oracle Q) :
    Semi Q (fun i => ¬ Answers e X i) := by
  have m : oracle (fun i => Mem (e.E (Nat.unpair i).1) (e.E (Nat.unpair i).2)) ≤ᵀ oracle Q :=
    r.decide a (on_pairs e (F := Mem) (.matrix (Bounded.mem (.coord 0) (.coord 1))))
      (on_pairs e (F := fun x y => ¬ Mem x y) (.matrix (Bounded.mem (.coord 0) (.coord 1)).neg))
  have g := (total_iff.mp m).comp (Total.right.pair
    (((total_iff.mp b).comp Total.right).branch (Total.right.comp Total.left)
      (Total.left.comp Total.left)))
  refine ⟨_, g, fun i => ?_⟩
  simp only [Nat.unpair_pair, bit_zero, Answers, violation]
  constructor
  · rintro ⟨x, ⟨p, n⟩ | ⟨p, n⟩⟩
    · exact ⟨e.E.symm x, by simp [bit, p, n]⟩
    · exact ⟨e.E.symm x, by simp [bit, p, n]⟩
  · rintro ⟨x, p⟩
    by_cases u : X (e.E x)
    · exact ⟨_, .inr ⟨by simpa [bit, u] using p, u⟩⟩
    · exact ⟨_, .inl ⟨by simpa [bit, u] using p, u⟩⟩

def Negative (R : ℕ → Prop) (X : Obj β → Prop) :=
  merge R (fun i => ¬ Answers e X i)

theorem negative_equiv (R : ℕ → Prop) (X : Obj β → Prop) :
    oracle (Negative e R X) ≡ᵀ oracle (Z e R X) := by
  refine ⟨merge_le (merge_left _ _) (complement_le (merge_right _ _)), merge_le (merge_left _ _) ?_⟩
  simpa only [not_not, Negative] using
    complement_le (merge_right R (fun i => ¬ Answers e X i))

theorem negative_ce (r : Oracle h R) (a : oracle R ≤ᵀ oracle Q)
    (b : oracle (fun i => X (e.E i)) ≤ᵀ oracle Q) :
    CE Q (Negative e R X) :=
  ((semi_of_le a).merge (negative_semi e r a b)).ce

theorem upper_bound (r : Oracle h R)
    (j : Jump (merge R (fun i => X (e.E i))) Q) :
    oracle (Z e R X) ≤ᵀ oracle Q :=
  (negative_equiv e R X).2.trans
    (j.complete _ (negative_ce e r (merge_left _ _) (merge_right _ _)))

theorem native_range (r : Oracle h R) (j : Jump R Q) (n : Native1 Mem X) :
    CE Q (Negative e R X) ∧ oracle (Negative e R X) ≡ᵀ oracle (Z e R X) :=
  ⟨negative_ce e r j.above (j.complete _ ((r.indices_iff h e).mp n)), negative_equiv e R X⟩

theorem diagonal_jump (r : Oracle h R) :
    Jump R (merge R (fun n => diagonal h (e.E n))) := by
  constructor
  · have a := ((r.native_iff h).mpr ((r.indices_iff h e).mp (diagonal_native h)))
    exact ((semi_of_le TuringReducible.rfl).merge (r.semi TuringReducible.rfl a)).ce
  · intro A c
    obtain ⟨k, t⟩ := diagonal_tag h ((r.native_iff h).mpr c)
    have p : Native2 Mem (fun x y => pair k x = y) :=
      .matrix ((simple_pair (Term.param k).simple (Term.coord 0).simple).eq (Term.coord 1).simple)
    have g := merge_left R (fun i => diagonal h (e.E i))
    have f := (r.operation e g p).comp (r.tagIndex e g)
    apply total_iff.mpr
    convert (total_iff.mp (merge_right R (fun i => diagonal h (e.E i)))).comp f using 1
    funext n
    have u : A n ↔ diagonal h (e.E (e.E.symm (pair k (e.E (e.E.symm (tag h n)))))) := by
      simp only [Equiv.apply_symm_apply, ← t, numbers_tag]
    by_cases a : A n
    · rw [bit_zero.mpr a]
      exact (bit_zero.mpr (u.mp a)).symm
    · rw [bit_one.mpr a]
      exact (bit_one.mpr (mt u.mpr a)).symm

theorem half_jump (r : Oracle h R) (n : Native1 Mem X)
    (m : Native1 Mem (fun x => ¬ X x)) (w : Weak Mem (diagonal h) X) :
    Jump R (Negative e R X) := by
  refine ⟨negative_ce e r TuringReducible.rfl (r.predicate e TuringReducible.rfl n m), fun A c => ?_⟩
  exact ((diagonal_jump e r).complete A c).trans
    (((weak_iff e r).mp w).trans (negative_equiv e R X).2)

theorem half_equiv (r : Oracle h R) (j : Jump R Q) (n : Native1 Mem X)
    (m : Native1 Mem (fun x => ¬ X x)) (w : Weak Mem (diagonal h) X) :
    oracle (Z e R X) ≡ᵀ oracle Q :=
  TuringEquivalent.trans _ _ _ (negative_equiv e R X).symm ((half_jump e r n m w).unique j)

end OrdinalRecursion.Splitting.Numerical
