module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalAnswers

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical

open Ordinal Order Eval Pairing
open scoped Computability

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} (e : Enumeration h)
  {X Y : Obj β → Prop} {A B R Q : ℕ → Prop}

theorem R_le_Z (R : ℕ → Prop) (X : Obj β → Prop) :
    oracle R ≤ᵀ oracle (Z e R X) := merge_left _ _

theorem answers_le_Z (R : ℕ → Prop) (X : Obj β → Prop) :
    oracle (Answers e X) ≤ᵀ oracle (Z e R X) := merge_right _ _

theorem semi_of_le (p : oracle A ≤ᵀ oracle Q) : Semi Q A := by
  refine ⟨_, (total_iff.mp p).comp Total.left, fun i => ?_⟩
  simp [bit_zero]

theorem complement_le (p : oracle A ≤ᵀ oracle Q) : oracle (fun i => ¬ A i) ≤ᵀ oracle Q := by
  apply total_iff.mpr
  convert (total_iff.mp p).branch (Total.const 1) (Total.const 0) using 1
  funext n
  by_cases k : A n <;> simp [bit, k]

theorem Oracle.semi (r : Oracle h R) (u : oracle R ≤ᵀ oracle Q)
    (a : Native1 Mem (Numbers h A)) : Semi Q A := by
  obtain ⟨k, d⟩ := r.universal A a
  refine ⟨_, (total_iff.mp u).comp ((Total.const k).pair Total.id), fun i => ?_⟩
  simp only [bit_zero, d]

theorem Oracle.decide (r : Oracle h R) (u : oracle R ≤ᵀ oracle Q)
    (a : Native1 Mem (Numbers h A)) (b : Native1 Mem (Numbers h (fun n => ¬ A n))) :
    oracle A ≤ᵀ oracle Q :=
  (r.semi u a).decide (r.semi u b)

theorem graph_native {F : ObjRel3 β} (f : Native3 Mem F) :
    Native1 Mem (Numbers h (fun n =>
      F (tag h (Nat.unpair n).1) (e.E (Nat.unpair (Nat.unpair n).2).1)
        (e.E (Nat.unpair (Nat.unpair n).2).2))) := by
  apply numbers_native h (F := fun n => ∃ i j P N,
    Decode n i j ∧ Question e j P N ∧ F i P N)
  · have n := (@Term.coord (Obj β) 1 0).lift.lift.lift.lift
    let v := coords (α := Obj β) 1
    have i := (Term.last (v := v)).lift.lift.lift
    have j := (Term.last (v := Bind v)).lift.lift
    have P := (Term.last (v := Bind (Bind v))).lift
    exact (((native_decode h).apply n i j).conj (((question_native e).apply j P .last).conj
      (f.apply i P .last))).ex.ex.ex.ex
  · intro n
    constructor
    · exact fun a => ⟨_, _, _, _, (decode_nat h).mpr ⟨rfl, rfl⟩, (question_tag e).mpr ⟨rfl, rfl⟩, a⟩
    · rintro ⟨_, _, _, _, d, q, a⟩
      obtain ⟨rfl, rfl⟩ := (decode_nat h).mp d
      obtain ⟨rfl, rfl⟩ := (question_tag e).mp q
      exact a

theorem Query.semi (r : Oracle h R) (a : Query h Y A) : Semi (Z e R Y) A := by
  obtain ⟨F, f, t⟩ := a
  obtain ⟨k, d⟩ := r.universal _ (graph_native e f)
  have l := total_iff.mp (R_le_Z e R Y)
  have m := total_iff.mp (answers_le_Z e R Y)
  have g := (l.comp ((Total.const k).pair
    ((Total.left.pair (Total.left.comp Total.right)).pair (Total.right.comp Total.right)))).sum
      (m.comp (Total.left.comp Total.right))
  refine ⟨_, g, fun i => ?_⟩
  simp only [Nat.unpair_pair, Nat.add_eq_zero_iff, bit_zero, t]
  constructor
  · rintro ⟨P, N, s, w⟩
    obtain ⟨z, u⟩ := (d (Nat.pair i (index e P N))).mp (by simp [index, s])
    exact ⟨Nat.pair (index e P N) z, by simpa only [Nat.unpair_pair, answers_index] using And.intro u w⟩
  · rintro ⟨v, u, b⟩
    have s := (d (Nat.pair i (Nat.unpair v).1)).mpr ⟨_, u⟩
    simp only [Nat.unpair_pair] at s
    exact ⟨_, _, s, b⟩

theorem query_iff_ce (r : Oracle h R) : Query h Y A ↔ CE (Z e R Y) A :=
  ⟨fun a => (a.semi e r).ce, Query.of_ce h (simulate_Z e r)⟩

theorem query_of_le (r : Oracle h R) (p : oracle A ≤ᵀ oracle (Z e R Y)) : Query h Y A :=
  (query_iff_ce e r).mpr (semi_of_le p).ce

/-- Strong reducibility is ordinary Turing reducibility of the complete
mixed answers joined with the oracle for the presentation. -/
theorem strong_iff (r : Oracle h R) :
    Strong Mem X Y ↔ oracle (Z e R X) ≤ᵀ oracle (Z e R Y) := by
  constructor
  · intro a
    exact merge_le (R_le_Z e _ _) ((((query_answers e).mpr a).semi e r).decide
      ((query_negative e (a.weak (ops h))).semi e r))
  · exact fun p => (query_answers e).mp (query_of_le e r ((answers_le_Z e _ _).trans p))

/-- For weak reducibility, only the point answers are needed on the left. -/
theorem weak_iff (r : Oracle h R) :
    Weak Mem X Y ↔ oracle (merge R (fun n => X (e.E n))) ≤ᵀ oracle (Z e R Y) := by
  constructor
  · rintro ⟨a, b⟩
    exact merge_le (R_le_Z e _ _) ((((query_points e).mpr a).semi e r).decide
      (((query_points e (X := fun x => ¬ X x)).mpr b).semi e r))
  · intro p
    have q := (merge_right _ _).trans p
    exact ⟨(query_points e).mp (query_of_le e r q),
      (query_points e (X := fun x => ¬ X x)).mp (query_of_le e r (complement_le q))⟩

end OrdinalRecursion.Splitting.Numerical
