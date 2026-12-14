module

public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.FinishRule

@[expose] public section

namespace OrdinalRecursion.Schedule

open Order Ordinal ZFSet Pairing Decision

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

theorem ex_dom {P : Obj β → Prop} :
    (∃ x, Mem x (domain h l) ∧ P x) ↔ ∃ i, P (obj h i) := by
  constructor
  · rintro ⟨x, hx, p⟩
    obtain ⟨i, rfl⟩ := (in_domain h l).1 hx
    exact ⟨i, p⟩
  · rintro ⟨i, p⟩
    exact ⟨_, in_dom h l i, p⟩

theorem ex_prior {P : Obj β → Prop} {i : StrictCofinalityIndex β} :
    (∃ x, Mem x (obj h i) ∧ P x) ↔ ∃ j, j < i ∧ P (obj h j) := by
  constructor
  · rintro ⟨x, hx, p⟩
    obtain ⟨j, hj, rfl⟩ := (within h).1 hx
    exact ⟨j, hj, p⟩
  · rintro ⟨j, hj, p⟩
    exact ⟨_, (obj_mem h _ _).2 hj, p⟩

theorem pair_eq (i j a b : StrictCofinalityIndex β) :
    (stageClock h l).pair i j = (stageClock h l).pair a b ↔ i = a ∧ j = b := by
  constructor
  · intro e
    exact ⟨by simpa only [stageClock, first_pair] using congrArg first e,
      by simpa only [stageClock, second_pair] using congrArg second e⟩
  · rintro ⟨rfl, rfl⟩
    rfl

namespace Finish

variable (F I H : Obj β)

def Event (j t : StrictCofinalityIndex β) : Prop := RowAt F (obj h t) (obj h j)

def Later (j t v : StrictCofinalityIndex β) : Prop := t < v ∧ ∃ i, i < j ∧ Event h F i v

def NextAt (j t v : StrictCofinalityIndex β) : Prop :=
  Later h F j t v ∧ ¬∃ u, u < v ∧ Later h F j t u

def Value (j t y : StrictCofinalityIndex β) : Prop :=
  RowAt H (obj h j) (obj h ((stageClock h l).pair t y))

def Rest (j t d : StrictCofinalityIndex β) : Prop :=
  (d = start h ∧ ¬∃ v, Later h F j t v) ∨
    ∃ v, NextAt h F j t v ∧ ∃ i, i < j ∧ Event h F i v ∧
      ∃ y, Value h l H i v y ∧ d = next h y

theorem after_at (j t v : StrictCofinalityIndex β) :
    After F (obj h j) (obj h t) (obj h v) ↔ Later h F j t v := by
  unfold After Later Event
  rw [obj_mem, ex_prior]

theorem first_at (j t v : StrictCofinalityIndex β) :
    First F (obj h j) (obj h t) (obj h v) ↔ NextAt h F j t v := by
  simp only [First, NextAt, ex_prior h, after_at]

theorem tail_at (j t d : StrictCofinalityIndex β) :
    Tail h l F (obj h j) (cut (obj h j) H) (obj h t) (obj h d) ↔ Rest h l F H j t d := by
  simp only [Tail, ex_dom h l, ex_prior h, first_at, after_at, eq_zero, cut_row, obj_mem,
    reads_at h l, successor_at, Rest, Value, Event]
  apply or_congr_right
  apply exists_congr
  intro v
  apply and_congr_right
  intro _
  apply exists_congr
  intro i
  apply and_congr_right
  intro ij
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨_, ⟨_, a⟩, y, rfl, e⟩
    exact ⟨y, a, e⟩
  · rintro ⟨y, a, e⟩
    exact ⟨_, ⟨ij, a⟩, y, rfl, e⟩

def Equations : Prop := ∀ j t y, Value h l H j t y ↔
  Event h F j t ∧ ∃ a, RowAt I (obj h j) (obj h a) ∧
    ∃ d, y = (stageClock h l).pair a d ∧ Rest h l F H j t d

theorem equations : ∃ H, Equations h l F I H := by
  obtain ⟨G, g⟩ := solution h l F I
  refine ⟨G, ?_⟩
  intro j t y
  rw [Value, g.2 _ (in_dom h l j) _ (in_dom h l _)]
  simp only [Rule, ex_dom h l, reads_at h l, pair_eq h l, tail_at, Event]
  constructor
  · rintro ⟨_, ev, _, ⟨rfl, rfl⟩, a, ha, d, e, r⟩
    exact ⟨ev, a, ha, d, e, r⟩
  · rintro ⟨ev, a, ha, d, e, r⟩
    exact ⟨_, ev, y, ⟨rfl, rfl⟩, a, ha, d, e, r⟩

end Finish
end OrdinalRecursion.Schedule
