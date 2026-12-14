module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Clock
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Run.FinalBirth
import Mathlib.Tactic.FinCases

@[expose] public section

namespace OrdinalRecursion

open Order Ordinal Schedule Pairing High

universe u
variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d : Γ → Obj β}

theorem StrictGraph.on_simple {E : Obj β → Obj β → Prop}
    (p : StrictGraph Mem E) (x : Simple v a) (y : Simple v b) :
    SigmaTwo Mem v (fun w => E (a w) (b w)) := by
  refine SigmaTwo.subst_simple p (f := fun w => ![a w, b w]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact x
  · exact y

theorem Strict3.on_simple {E : Obj β → Obj β → Obj β → Prop}
    (p : Strict3 Mem E) (x : Simple v a) (y : Simple v b) (z : Simple v c) :
    SigmaTwo Mem v (fun w => E (a w) (b w) (c w)) := by
  refine SigmaTwo.subst_simple p (f := fun w => ![a w, b w, c w]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact x
  · exact y
  · exact z

theorem Strict4.on_simple {E : Obj β → Obj β → Obj β → Obj β → Prop}
    (p : Strict4 Mem E) (x : Simple v a) (y : Simple v b) (z : Simple v c) (t : Simple v d) :
    SigmaTwo Mem v (fun w => E (a w) (b w) (c w) (d w)) := by
  refine SigmaTwo.subst_simple p (f := fun w => ![a w, b w, c w, d w]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact x
  · exact y
  · exact z
  · exact t

namespace Short.Base

variable {h : IsSuccLimit β} {l : CofBelow β} (B : Base h l)

def InRange (n : Obj β) : Prop :=
  MainSlot h l n ∧ Cut B.plan.length (left h l (clockLabel h l n))

def On (n e : Obj β) : Prop :=
  B.InRange n ∧ B.plan.accept (right h l (left h l (clockLabel h l n)))
    (right h l (clockLabel h l n)) n e

def Off (n : Obj β) : Prop :=
  ¬B.InRange n ∨ B.plan.decline (right h l (left h l (clockLabel h l n)))
    (right h l (clockLabel h l n)) n

theorem range_test (x : Simple v a) :
    Bounded Mem v (fun w => B.InRange (a w)) := by
  have y := simple_left h l (simple_left h l (simple_left h l x))
  exact (main_test h l x).conj ((simple_left h l y).mem
    (Term.param (point h B.plan.cardinal.1)).simple)

theorem on_test : StrictGraph Mem B.On := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := (@Term.coord (Obj β) 2 0).simple
  have y := simple_left h l (simple_left h l (simple_left h l t))
  exact (SigmaOne.strict (.matrix (B.range_test t))).conj
    (B.plan.positive.on_simple (simple_right h l (simple_left h l y))
      (simple_right h l y) t (Term.coord 1).simple)

theorem off_test : StrictPredicate Mem B.Off := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := (@Term.coord (Obj β) 1 0).simple
  have y := simple_left h l (simple_left h l (simple_left h l t))
  exact (SigmaOne.strict (.matrix (B.range_test t).neg)).disj
    (B.plan.negative.on_simple (simple_right h l (simple_left h l y))
      (simple_right h l y) t)

theorem primary_iff (n : StrictCofinalityIndex β) :
    B.Primary n ↔ MainSlot h l (obj h n) ∧ B.Enabled (who n) n := by
  constructor
  · rintro ⟨a, q, m, en, slot⟩
    obtain ⟨s, rfl, _, _⟩ := (slot_iff h l _ _ _ _).1 slot
    exact ⟨s, en⟩
  · rintro ⟨s, e⟩
    exact ⟨_, query n, next h n, e, (slot_iff h l _ _ _ _).2 ⟨s, rfl, rfl, rfl⟩⟩

theorem visit_iff (n a q m : StrictCofinalityIndex β) :
    B.Visit a q n m ↔ B.Primary n ∧ who n = a ∧ query n = q ∧ next h n = m := by
  constructor
  · intro v
    exact ⟨v.primary, ((slot_iff h l _ _ _ _).1 v.2).2⟩
  · rintro ⟨v, rfl, rfl, rfl⟩
    obtain ⟨s, e⟩ := (B.primary_iff n).1 v
    exact ⟨e, (slot_iff h l _ _ _ _).2 ⟨s, rfl, rfl, rfl⟩⟩

theorem seen_iff (n a : StrictCofinalityIndex β) : B.Seen a n ↔ B.Primary n ∧ who n = a := by
  constructor
  · rintro ⟨q, m, v⟩
    exact ⟨v.primary, ((B.visit_iff _ _ _ _).1 v).2.1⟩
  · rintro ⟨u, rfl⟩
    exact ⟨query n, next h n, (B.visit_iff _ _ _ _).2 ⟨u, rfl, rfl, rfl⟩⟩

theorem on_iff (n : StrictCofinalityIndex β) (e : Obj β) :
    B.On (obj h n) e ↔ B.Primary n ∧ B.descriptor (who n) = e := by
  rw [B.primary_iff]
  simp only [On, InRange, who_at, left_at, right_at, Enabled, descriptor]
  rw [show Cut B.plan.length (obj h (first (who n))) ↔
    (first (who n)).val < B.plan.length from cut_point h _]
  by_cases g : (first (who n)).val < B.plan.length
  · rw [B.plan.yes _ _ _ _ ((snd_le _).trans_lt g)]
    simp only [g, and_true, true_and, and_assoc]
  · simp only [g, and_false, false_and]

theorem off_iff (n : StrictCofinalityIndex β) : B.Off (obj h n) ↔ ¬ B.Primary n := by
  rw [B.primary_iff]
  simp only [Off, InRange, who_at, left_at, right_at, Enabled]
  rw [show Cut B.plan.length (obj h (first (who n))) ↔
    (first (who n)).val < B.plan.length from cut_point h _]
  by_cases g : (first (who n)).val < B.plan.length
  · rw [B.plan.no _ _ _ ((snd_le _).trans_lt g)]
    simp only [g, and_true, true_and, not_and_or]
  · simp only [g, and_false, false_and, not_false_eq_true, true_or]

def QueryAt (n U V w : Obj β) : Prop :=
  B.cat.entry (left h l (clockQuery h l n)) U ∧
    B.cat.entry (left h l (right h l (clockQuery h l n))) V ∧
      B.cat.entry (right h l (right h l (clockQuery h l n))) w

theorem query_test : Strict4 Mem B.QueryAt := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := @Term.coord (Obj β) 4
  have q := simple_right h l (simple_left h l (simple_left h l (t 0).simple))
  have r := simple_right h l q
  exact (B.cat.strict.on_simple (simple_left h l q) (t 1).simple).conj
    ((B.cat.strict.on_simple (simple_left h l r) (t 2).simple).conj
      (B.cat.strict.on_simple (simple_right h l r) (t 3).simple))

theorem query_iff (n : StrictCofinalityIndex β) (U V w : Obj β) :
    B.QueryAt (obj h n) U V w ↔ B.Decode (query n) U V w := by
  simp only [QueryAt, query_at, left_at, right_at, B.cat.read, Decode]

end Short.Base
end OrdinalRecursion
