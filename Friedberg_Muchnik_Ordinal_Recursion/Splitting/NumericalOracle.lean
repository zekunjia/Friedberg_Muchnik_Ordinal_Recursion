module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalPresentation

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical

open Ordinal Order Eval Pairing

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β)

theorem decode_nat {a b : Obj β} {n : ℕ} :
    Decode (tag h n) a b ↔ a = tag h (Nat.unpair n).1 ∧ b = tag h (Nat.unpair n).2 := by
  have d : Decode (tag h n) (tag h (Nat.unpair n).1) (tag h (Nat.unpair n).2) :=
    (decode_point h _ _ _).2 (by rw [code_nat, Nat.pair_unpair])
  constructor
  · exact fun p => Names.split_unique p d
  · rintro ⟨rfl, rfl⟩
    exact d

theorem pair_nat {a b : ℕ} {x : Obj β} :
    Decode x (tag h a) (tag h b) ↔ x = tag h (Nat.pair a b) := by
  have d : Decode (tag h (Nat.pair a b)) (tag h a) (tag h b) :=
    (decode_point h _ _ _).2 (code_nat _ _)
  exact ⟨fun p => Names.join_unique p d, fun e => e.symm ▸ d⟩

theorem decode_pair {a b : ℕ} {x y : Obj β} :
    Decode (tag h (Nat.pair a b)) x y ↔ x = tag h a ∧ y = tag h b := by
  rw [decode_nat, Nat.unpair_pair]

theorem at_tag (e : Enumeration h) (n : ℕ) (x : Obj β) :
    At h e.E (tag h n) x ↔ e.E n = x := by
  simp only [At, tag_eq]
  exact ⟨fun ⟨_, u, t⟩ => u.symm ▸ t, fun u => ⟨_, rfl, u⟩⟩

def Numbers (A : ℕ → Prop) (x : Obj β) := ∃ i, x = tag h i ∧ A i

theorem numbers_tag {A : ℕ → Prop} {n : ℕ} : Numbers h A (tag h n) ↔ A n := by
  simp only [Numbers, tag_eq]
  exact ⟨fun ⟨_, u, t⟩ => u.symm ▸ t, fun u => ⟨_, rfl, u⟩⟩

theorem numbers_native {A : ℕ → Prop} {F : Obj β → Prop}
    (f : Native1 Mem F) (e : ∀ n, A n ↔ F (tag h n)) : Native1 Mem (Numbers h A) := by
  apply ((SigmaOne.matrix (Bounded.cut h (omega0_le_of_isSuccLimit h) (.coord 0))).conj f).congr
  intro w
  constructor
  · rintro ⟨c, u⟩
    obtain ⟨n, a⟩ := (number_iff h).mp c
    exact ⟨n, a, (e n).mpr (a ▸ u)⟩
  · rintro ⟨n, b, v⟩
    exact ⟨(number_iff h).mpr ⟨_, b⟩, b.symm ▸ (e n).mp v⟩

theorem complement_native {A : ℕ → Prop} (b : Native1 Mem (Numbers h (fun n => ¬ A n))) :
    Native1 Mem (fun x => ¬ Numbers h A x) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  apply ((SigmaOne.matrix (Bounded.cut h (omega0_le_of_isSuccLimit h) (.coord 0)).neg).disj b).congr
  intro w
  by_cases t : Cut ω (w 0)
  · obtain ⟨n, a⟩ := (number_iff h).mp t
    simp only [cut_tag, not_true, false_or, a, numbers_tag]
  · exact iff_of_true (.inl t) (fun ⟨_, b, _⟩ => t ((number_iff h).mpr ⟨_, b⟩))

structure Oracle (R : ℕ → Prop) : Prop where
  yes : Native1 Mem (Numbers h R)
  no : Native1 Mem (Numbers h (fun n => ¬ R n))
  universal : ∀ A, Native1 Mem (Numbers h A) →
    ∃ e, ∀ n, A n ↔ ∃ k, R (Nat.pair e (Nat.pair n k))

theorem matrix_column (e : Enumeration h) {Q : Obj β → Obj β → Obj β → Prop}
    (q : Matrix3 Q) :
    Native1 Mem (Numbers h (fun k =>
      Q (e.E (Nat.unpair k).1) (tag h (Nat.unpair (Nat.unpair k).2).1)
        (e.E (Nat.unpair (Nat.unpair k).2).2))) := by
  let X := fun x => ∃ a b i j y z, Decode x a b ∧ Decode b i j ∧
    At h e.E a y ∧ At h e.E j z ∧ Q y i z
  have u : Native1 Mem X := by
    let v := coords (α := Obj β) 1
    have x := (@Term.coord (Obj β) 1 0).lift.lift.lift.lift.lift.lift
    have a := (Term.last (v := v)).lift.lift.lift.lift.lift
    have b := (Term.last (v := Bind v)).lift.lift.lift.lift
    have i := (Term.last (v := Bind (Bind v))).lift.lift.lift
    have j := (Term.last (v := Bind (Bind (Bind v)))).lift.lift
    have y := (Term.last (v := Bind (Bind (Bind (Bind v))))).lift
    have d := native_decode h
    exact ((d.apply x a b).conj ((d.apply b i j).conj ((e.graph.apply a y).conj
      ((e.graph.apply j .last).conj (.matrix (q.apply y i .last)))))).ex.ex.ex.ex.ex.ex
  apply numbers_native h u
  intro n
  unfold X
  simp only [decode_nat]
  constructor
  · exact fun b => ⟨_, _, _, _, _, _, ⟨rfl, rfl⟩, (decode_nat h).mpr ⟨rfl, rfl⟩, (at_tag h e _ _).mpr rfl,
      (at_tag h e _ _).mpr rfl, b⟩
  · rintro ⟨_, _, _, _, _, _, ⟨rfl, rfl⟩, u, a, b, q⟩
    obtain ⟨rfl, rfl⟩ := (decode_nat h).mp u
    obtain rfl := (at_tag h e _ _).mp a
    obtain rfl := (at_tag h e _ _).mp b
    exact q

/-- A single oracle with both point signs Σ₁ enumerates every Σ₁ subset of
the natural numbers by existential search. It records the bounded matrix
of a fixed universal relation, with arbitrary witnesses named by E. -/
theorem exists_oracle (e : Enumeration h) : ∃ R, Oracle h R := by
  obtain ⟨Q, q, d⟩ := (FixedPoint.native h (universalTable_spec h)).matrix3 h
  refine ⟨_, matrix_column h e q, matrix_column h e (Q := fun a b c => ¬ Q a b c) q.neg,
    fun A a => ?_⟩
  obtain ⟨i, u⟩ := (FixedPoint.universal h (universalTable_spec h) _).mp a
  refine ⟨e.E.symm i, fun n => ?_⟩
  rw [← numbers_tag h (A := A) (n := n), ← u, d]
  simp only [Nat.unpair_pair, Equiv.apply_symm_apply]
  exact ⟨fun ⟨x, m⟩ => ⟨e.E.symm x, by simpa using m⟩, fun ⟨_, m⟩ => ⟨_, m⟩⟩

end OrdinalRecursion.Splitting.Numerical
