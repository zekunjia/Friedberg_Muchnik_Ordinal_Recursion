module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalEncoding

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical

open Ordinal Order Eval Pairing
open scoped Computability

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} (e : Enumeration h)
  {X Y : Obj β → Prop} {A B R : ℕ → Prop}

def Answers (X : Obj β → Prop) (n : ℕ) :=
  H Mem X (e.E (Nat.unpair n).1) (e.E (Nat.unpair n).2)

def Z (R : ℕ → Prop) (X : Obj β → Prop) := merge R (Answers e X)

def Question (n P N : Obj β) :=
  ∃ i j, Decode n i j ∧ At h e.E i P ∧ At h e.E j N

theorem question_native : Native3 Mem (Question e) := by
  have c (i : Fin 3) := (@Term.coord (Obj β) 3 i).lift.lift
  have i := (Term.last (v := coords (α := Obj β) 3)).lift
  exact (((native_decode h).apply (c 0) i .last).conj ((e.graph.apply i (c 1)).conj
    (e.graph.apply .last (c 2)))).ex.ex

theorem question_tag {i : ℕ} {P N : Obj β} :
    Question e (tag h i) P N ↔ e.E (Nat.unpair i).1 = P ∧ e.E (Nat.unpair i).2 = N := by
  constructor
  · rintro ⟨_, _, d, p, n⟩
    obtain ⟨rfl, rfl⟩ := (decode_nat h).mp d
    exact ⟨(at_tag h e _ _).mp p, (at_tag h e _ _).mp n⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, _, (decode_nat h).mpr ⟨rfl, rfl⟩, (at_tag h e _ _).mpr rfl, (at_tag h e _ _).mpr rfl⟩

noncomputable def index (P N : Obj β) := Nat.pair (e.E.symm P) (e.E.symm N)

theorem question_index (P N : Obj β) : Question e (tag h (index e P N)) P N := by
  simp [question_tag, index]

theorem answers_index (P N : Obj β) : Answers e X (index e P N) ↔ H Mem X P N := by
  simp [Answers, index]

theorem Query.merged (a : Query h Y A) (b : Query h Y B) : Query h Y (merge A B) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨F, f, s⟩ := a
  obtain ⟨G, g, t⟩ := b
  refine ⟨fun x U V => ∃ i j, Decode x i j ∧
    ((i = tag h 0 ∧ F j U V) ∨ (i ≠ tag h 0 ∧ G j U V)), ?_, fun n => ?_⟩
  · have c (i : Fin 3) := (@Term.coord (Obj β) 3 i).lift.lift
    have i := (Term.last (v := coords (α := Obj β) 3)).lift
    have z := Bounded.eq (R := Mem) i (.param (tag h 0))
    exact (((native_decode h).apply (c 0) i .last).conj
      (((SigmaOne.matrix z).conj (f.apply .last (c 1) (c 2))).disj
        ((SigmaOne.matrix z.neg).conj (g.apply .last (c 1) (c 2))))).ex.ex
  · simp only [decode_nat, and_assoc, exists_and_left, exists_eq_left, tag_eq, ne_eq]
    unfold merge
    split
    · next q => simpa only [q, true_and, not_true, false_and, or_false] using s (Nat.unpair n).2
    · next q => simpa only [q, false_and, not_false_eq_true, true_and, false_or] using t (Nat.unpair n).2

theorem query_points : Query h Y (fun n => X (e.E n)) ↔ Test Mem X Y := by
  constructor
  · rintro ⟨F, f, a⟩
    refine ⟨fun x U V => ∃ i, At h e.E i x ∧ F i U V, ?_, fun x => ?_⟩
    · have c (i : Fin 3) := (@Term.coord (Obj β) 3 i).lift
      exact ((e.graph.apply .last (c 0)).conj (f.apply .last (c 1) (c 2))).ex
    · constructor
      · intro m
        obtain ⟨U, V, p, q⟩ := (a (e.E.symm x)).mp (by simpa using m)
        exact ⟨U, V, ⟨_, ⟨_, rfl, e.E.apply_symm_apply x⟩, p⟩, q⟩
      · rintro ⟨U, V, ⟨_, ⟨i, rfl, rfl⟩, p⟩, q⟩
        exact (a i).mpr ⟨U, V, p, q⟩
  · rintro ⟨F, f, a⟩
    refine ⟨fun i U V => ∃ x, At h e.E i x ∧ F x U V, ?_, fun n => ?_⟩
    · have c (i : Fin 3) := (@Term.coord (Obj β) 3 i).lift
      exact ((e.graph.apply (c 0) .last).conj (f.apply .last (c 1) (c 2))).ex
    · simpa only [at_tag, exists_eq_left'] using a (e.E n)

theorem query_pairs {C : Obj β → Obj β → Prop} :
    Query h Y (fun n => C (e.E (Nat.unpair n).1) (e.E (Nat.unpair n).2)) ↔
      ∃ F, Native4 Mem F ∧ ∀ P N, C P N ↔ Accepts Mem Y F P N := by
  constructor
  · rintro ⟨F, f, a⟩
    refine ⟨fun P N U V => ∃ i, Cut ω i ∧ Question e i P N ∧ F i U V, ?_, fun P N => ?_⟩
    · have c (i : Fin 4) := (@Term.coord (Obj β) 4 i).lift
      exact ((SigmaOne.matrix (Bounded.cut h (omega0_le_of_isSuccLimit h) .last)).conj
        (((question_native e).apply .last (c 0) (c 1)).conj (f.apply .last (c 2) (c 3)))).ex
    · constructor
      · intro m
        obtain ⟨U, V, p, q⟩ := (a (index e P N)).mp (by simpa [index] using m)
        exact ⟨U, V, ⟨_, cut_tag h _, question_index e P N, p⟩, q⟩
      · rintro ⟨U, V, ⟨i, c, s, p⟩, q⟩
        obtain ⟨n, rfl⟩ := (number_iff h).mp c
        obtain ⟨rfl, rfl⟩ := (question_tag e).mp s
        exact (a n).mpr ⟨U, V, p, q⟩
  · rintro ⟨F, f, a⟩
    refine ⟨fun i U V => ∃ P N, Question e i P N ∧ F P N U V, ?_, fun n => ?_⟩
    · have c (i : Fin 3) := (@Term.coord (Obj β) 3 i).lift.lift
      have P := (Term.last (v := coords (α := Obj β) 3)).lift
      exact (((question_native e).apply (c 0) P .last).conj
        (f.apply P .last (c 1) (c 2))).ex.ex
    · simpa only [question_tag, and_assoc, exists_and_left, exists_eq_left', Accepts] using
        a (e.E (Nat.unpair n).1) (e.E (Nat.unpair n).2)

theorem query_answers : Query h Y (Answers e X) ↔ Strong Mem X Y :=
  query_pairs e (C := H Mem X)

theorem violation (P N : Obj β) :
    ¬ H Mem X P N ↔ ∃ x, (Mem x P ∧ ¬ X x) ∨ (Mem x N ∧ X x) := by
  constructor
  · intro a
    by_contra z
    exact a ⟨fun x m => by_contra fun f => z ⟨x, .inl ⟨m, f⟩⟩, fun x m f => z ⟨x, .inr ⟨m, f⟩⟩⟩
  · rintro ⟨x, ⟨m, f⟩ | ⟨m, f⟩⟩ u
    · exact f (u.1 x m)
    · exact u.2 x m f

theorem query_negative (w : Weak Mem X Y) : Query h Y (fun n => ¬ Answers e X n) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨⟨F, f, p⟩, ⟨G, g, q⟩⟩ := w
  apply (query_pairs e (C := fun P N => ¬ H Mem X P N)).mpr
  refine ⟨fun P N U V => ∃ x, (Mem x P ∧ G x U V) ∨ (Mem x N ∧ F x U V), ?_, fun P N => ?_⟩
  · have c (i : Fin 4) := (@Term.coord (Obj β) 4 i).lift
    exact (((SigmaOne.matrix (Bounded.mem .last (c 0))).conj (g.apply .last (c 2) (c 3))).disj
      ((SigmaOne.matrix (Bounded.mem .last (c 1))).conj (f.apply .last (c 2) (c 3)))).ex
  · rw [violation]
    constructor
    · rintro ⟨x, ⟨m, b⟩ | ⟨m, b⟩⟩
      · obtain ⟨U, V, i, k⟩ := (q x).mp b
        exact ⟨U, V, ⟨x, .inl ⟨m, i⟩⟩, k⟩
      · obtain ⟨U, V, i, k⟩ := (p x).mp b
        exact ⟨U, V, ⟨x, .inr ⟨m, i⟩⟩, k⟩
    · rintro ⟨U, V, ⟨x, ⟨m, b⟩ | ⟨m, b⟩⟩, k⟩
      · exact ⟨x, .inl ⟨m, (q x).mpr ⟨_, _, b, k⟩⟩⟩
      · exact ⟨x, .inr ⟨m, (p x).mpr ⟨_, _, b, k⟩⟩⟩

theorem simulate_Z (r : Oracle h R) : Simulates h unrestricted Y (oracle (Z e R Y)) := by
  apply simulate_oracle h
  · exact (Query.of_native h r.yes).merged ((query_answers e).mpr (Strong.refl Mem Y))
  · have k : (fun i => ¬ Z e R Y i) = merge (fun i => ¬ R i) (fun i => ¬ Answers e Y i) := by
      funext i
      unfold Z merge
      split <;> rfl
    rw [k]
    exact (Query.of_native h r.no).merged (query_negative e ((Strong.refl Mem Y).weak (ops h)))

end OrdinalRecursion.Splitting.Numerical
