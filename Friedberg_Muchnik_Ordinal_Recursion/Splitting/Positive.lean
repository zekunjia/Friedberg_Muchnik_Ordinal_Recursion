module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Diagonal
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Join

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Eval

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) {A D Y : Obj β → Prop}

def positive (A : Obj β → Prop) (P : Obj β) : Prop := ∀ x, Mem x P → A x

def negative (A : Obj β → Prop) (N : Obj β) : Prop := ∀ x, Mem x N → ¬ A x

theorem strictGraph_iff_code {S : Obj β → Obj β → Prop} :
    StrictGraph Mem S ↔
      ∃ e, ∀ P U, S P U ↔ ∃ w, ¬ SectionOfCode h e (triple P U w) := by
  constructor
  · intro s
    obtain ⟨R, n, spec⟩ := s.rejection h
    let X := fun z => ∃ P U w, z = triple P U w ∧ R P U w
    have nx : Native1 Mem X := by
      have z := (@Term.coord (Obj β) 1 0).lift.lift.lift
      have P := (Term.last (v := coords (α := Obj β) 1)).lift.lift
      have U := (Term.last (v := Bind (coords (α := Obj β) 1))).lift
      have eq := z.simple.eq (simple_triple_of_terms P U .last)
      exact ((SigmaOne.matrix eq).conj (n.apply P U .last)).ex.ex.ex
    obtain ⟨e, code⟩ := (FixedPoint.universal h (universalTable_spec h) X).mp nx
    refine ⟨e, fun P U => ?_⟩
    rw [spec]
    refine exists_congr fun w => ?_
    rw [SectionOfCode, code]
    apply not_congr
    constructor
    · exact fun r => ⟨P, U, w, rfl, r⟩
    · rintro ⟨a, b, c, eq, r⟩
      obtain ⟨rfl, rfl, rfl⟩ := triple_eq.mp eq
      exact r
  · rintro ⟨e, code⟩
    have t := @Term.coord (Obj β) 2
    have q := simple_triple_of_terms (t 0).lift (t 1).lift .last
    have app := (FixedPoint.native h (universalTable_spec h)).on_simple (Term.param e).simple q
    exact (SigmaTwo.rejection app).ex.congr fun w => (code (w 0) (w 1)).symm

theorem strict_negative (n : Native1 Mem A) : StrictPredicate Mem (negative A) := by
  have t := @Term.coord (Obj β) 1 0
  have hits := ((SigmaOne.matrix (.mem .last t.lift)).conj (n.apply .last)).ex
  exact (SigmaTwo.rejection hits).congr fun _ =>
    ⟨fun b x hx a => b ⟨x, hx, a⟩, fun b ⟨x, hx, a⟩ => b x hx a⟩

theorem strict_positive (n : Native1 Mem (fun x => ¬ A x)) : StrictPredicate Mem (positive A) := by
  have t := @Term.coord (Obj β) 1 0
  have hits := ((SigmaOne.matrix (.mem .last t.lift)).conj (n.apply .last)).ex
  exact (SigmaTwo.rejection hits).congr fun _ =>
    ⟨fun b x hx => not_not.mp fun a => b ⟨x, hx, a⟩, fun b ⟨x, hx, a⟩ => a (b x hx)⟩

include h in
theorem strict_of_test (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    {X : Obj β → Prop} (t : Test Mem X D) : StrictPredicate Mem X := by
  obtain ⟨E, e, spec⟩ := t
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have x := (@Term.coord (Obj β) 1 0).lift.lift
  have U := (Term.last (v := coords (α := Obj β) 1)).lift
  have check := ((strict_positive m).apply U).conj ((strict_negative n).apply .last)
  exact ((e.apply x U .last).strict.conj check).ex.ex.congr (fun w => (spec (w 0)).symm)

theorem test_of_strict (wk : Weak Mem (diagonal h) D)
    {X : Obj β → Prop} (s : StrictPredicate Mem X) : Test Mem X D := by
  obtain ⟨R, nr, spec⟩ := s.rejection h
  obtain ⟨k, tag⟩ := diagonal_tag h nr.pack_pairs
  have step (x w : Obj β) : R x w ↔ diagonal h (pair k (pair x w)) := by
    rw [← tag]
    constructor
    · exact fun r => ⟨x, w, rfl, r⟩
    · rintro ⟨a, b, eq, r⟩
      obtain ⟨rfl, rfl⟩ := pair_eq.mp eq
      exact r
  obtain ⟨E, e, neg⟩ := wk.2
  refine ⟨fun x U V => ∃ w, E (triple k x w) U V, ?_, fun x => ?_⟩
  · have t := @Term.coord (Obj β) 3
    have q := simple_triple_of_terms (.param k) (t 0).lift .last
    exact (e.on_simple q (t 1).lift.simple (t 2).lift.simple).ex
  · rw [spec]
    constructor
    · rintro ⟨w, r⟩
      obtain ⟨U, V, e', ok⟩ := (neg _).mp ((step x w).not.mp r)
      exact ⟨U, V, ⟨w, e'⟩, ok⟩
    · rintro ⟨U, V, ⟨w, e'⟩, ok⟩
      exact ⟨w, (step x w).not.mpr ((neg _).mpr ⟨U, V, e', ok⟩)⟩

theorem strong_iff_strict_positive (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) (a : Native1 Mem A) :
    Strong Mem A D ↔ StrictPredicate Mem (positive A) := by
  constructor
  · exact fun r => strict_of_test h n m (r.separate (ops h)).1
  · intro s
    exact Separate.strong (ops h) ⟨test_of_strict h wk s, test_of_strict h wk (strict_negative a)⟩

theorem join_le_join_left_iff :
    Strong Mem (join h D A) (join h D Y) ↔ Strong Mem A (join h D Y) :=
  (join_le_iff h).trans (and_iff_right (le_join_left h))

theorem positive_of_strong_join (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (y : Native1 Mem Y) (r : Strong Mem A (join h D Y)) :
    ∃ S, StrictGraph Mem S ∧ ∀ P, positive A P ↔ ∃ U, S P U ∧ positive Y U := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨R, nr, spec⟩ := (le_join_iff h).mp r
  let S := fun P U => ∃ C E V, R P (ops h).empty C E U V ∧ H Mem D C E ∧ negative Y V
  refine ⟨S, ?_, fun P => ?_⟩
  · have t := @Term.coord (Obj β) 2
    have C := (Term.last (v := coords (α := Obj β) 2)).lift.lift
    have E := (Term.last (v := Bind (coords (α := Obj β) 2))).lift
    have table := nr.apply (t 0).lift.lift.lift (.param (ops h).empty) C E
      (t 1).lift.lift.lift .last
    have check := ((strict_positive m).apply C).conj ((strict_negative n).apply E)
    exact (table.strict.conj (check.conj ((strict_negative y).apply .last))).ex.ex.ex
  · have p := (H.empty_right (ops h).empty_spec A P).symm.trans (spec P (ops h).empty)
    refine p.trans ?_
    constructor
    · rintro ⟨C, E, U, V, row, d, u, v⟩
      exact ⟨U, ⟨C, E, V, row, d, v⟩, u⟩
    · rintro ⟨U, ⟨C, E, V, row, d, v⟩, u⟩
      exact ⟨C, E, U, V, row, d, u, v⟩

theorem strong_join_of_positive (wk : Weak Mem (diagonal h) D)
    (a : Native1 Mem A) {S : Obj β → Obj β → Prop} (s : StrictGraph Mem S)
    (spec : ∀ P, positive A P ↔ ∃ U, S P U ∧ positive Y U) :
    Strong Mem A (join h D Y) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let X := fun z => ∃ P N U, z = triple P N U ∧ S P U ∧ negative A N
  have sx : StrictPredicate Mem X := by
    have z := (@Term.coord (Obj β) 1 0).lift.lift.lift
    have P := (Term.last (v := coords (α := Obj β) 1)).lift.lift
    have N := (Term.last (v := Bind (coords (α := Obj β) 1))).lift
    have eq := z.simple.eq (simple_triple_of_terms P N .last)
    have check := (s.apply P .last).conj ((strict_negative a).apply N)
    exact ((SigmaOne.matrix eq).strict.conj check).ex.ex.ex
  obtain ⟨E, e, test⟩ := test_of_strict h wk sx
  refine (le_join_iff h).mpr ⟨fun P N C B U V =>
    E (triple P N U) C B ∧ V = (ops h).empty, ?_, fun P N => ?_⟩
  · have t := @Term.coord (Obj β) 6
    have q := simple_triple_of_terms (t 0) (t 1) (t 4)
    exact (e.on_simple q (t 2).simple (t 3).simple).conj (.matrix (.eq (t 5) (.param _)))
  · constructor
    · rintro ⟨p, n⟩
      obtain ⟨U, u, ok⟩ := (spec P).mp p
      have yes : X (triple P N U) := ⟨P, N, U, rfl, u, n⟩
      obtain ⟨C, B, row, d⟩ := (test _).mp yes
      exact ⟨C, B, U, _, ⟨row, rfl⟩, d, (H.empty_right (ops h).empty_spec Y U).mpr ok⟩
    · rintro ⟨C, B, U, V, ⟨row, _⟩, d, ok⟩
      obtain ⟨p, n, u, eq, su, nn⟩ := (test _).mpr ⟨C, B, row, d⟩
      obtain ⟨rfl, rfl, rfl⟩ := triple_eq.mp eq
      exact ⟨(spec P).mpr ⟨U, su, ok.1⟩, nn⟩

/-- If both signs of `D` are β-r.e. and the diagonal is weakly reducible to `D`,
strong comparison with `D ⊕ Y` is equivalent to testing positive supports
against `Y` by a single prenex Σ₂ relation. -/
theorem strong_join_iff_positive (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) (a : Native1 Mem A) (y : Native1 Mem Y) :
    Strong Mem A (join h D Y) ↔
      ∃ S, StrictGraph Mem S ∧ ∀ P, positive A P ↔ ∃ U, S P U ∧ positive Y U :=
  ⟨positive_of_strong_join h n m y, fun ⟨_, s, spec⟩ => strong_join_of_positive h wk a s spec⟩

end OrdinalRecursion.Splitting
