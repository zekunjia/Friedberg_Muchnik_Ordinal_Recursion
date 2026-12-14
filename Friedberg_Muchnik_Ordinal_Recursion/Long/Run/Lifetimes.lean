module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Birth
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.DecisionLaws
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.Layout
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.Spec

namespace OrdinalRecursion.Long.Run

@[expose] public section

open Order Ordinal Schedule ZFSet

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d}
  {G : StrictCofinalityIndex β → Obj β} {y : Block β} {a b : Set.Iio ρ}
  {r s j m n : StrictCofinalityIndex β}

structure Lifetimes (R : Run t d)
    (G : StrictCofinalityIndex β → Obj β) : Prop extends R.Layout G where
  visits : ∀ n, (R.step n).visits =
    t.attendance (d.span l n) (obj h n) (d.cut n) (R.step n).opens
  births : ∀ n, (R.step n).births =
    t.initialTable (d.span l n) (G n) (obj h n)

namespace Lifetimes

open Labels

variable (p : R.Lifetimes G)
include p

theorem visit_iff (u : R.Metadata) :
    R.Visit y b n ↔ t.Valid y b ∧ Mem (blockObj h y) (R.step n).opens ∧
      Primary h l (obj h n) ∧ source h l (obj h n) = boolObj h (t.source y b) ∧
      b.val < d.u n.val := by
  rw [Visit, Input.Visited, p.visits, t.attendance_iff, Attend, t.validSide_iff]
  constructor
  · rintro ⟨_, _, pri, op, mb, v, side⟩
    exact ⟨v, op, pri, side, toZFSet_mem_toZFSet_iff.mp mb⟩
  · rintro ⟨v, op, pri, side, lt⟩
    have my := ((u.opens n y).mp op).1
    rw [p.bound] at my
    have mb : Mem (t.labelObj b) (d.cut n) := toZFSet_mem_toZFSet_iff.mpr lt
    exact ⟨my, d.span_cut l n mb, pri, op, mb, v, side⟩

theorem visit (u : R.Metadata) (y : Block β) (b : Set.Iio ρ) (n m : StrictCofinalityIndex β)
    (v : t.Valid y b) (op : Mem (blockObj h y) (R.step n).opens)
    (slot : Slots h l (t.source y b) n m) (lt : b.val < d.u n.val) : R.Visit y b n :=
  (p.visit_iff u).mpr ⟨v, op, (slot.stages h l).1, (slot.stages h l).2.1, lt⟩

theorem primary (u : R.Metadata) (y : Block β) (b : Set.Iio ρ) (n : StrictCofinalityIndex β)
    (v : R.Visit y b n) : Primary h l (obj h n) := ((p.visit_iff u).mp v).2.2.1

theorem visited (u : R.Metadata) (y : Block β) (b : Set.Iio ρ) (n : StrictCofinalityIndex β)
    (v : R.Visit y b n) : Mem (blockObj h y) (R.step n).opens := ((p.visit_iff u).mp v).2.1

theorem birth_iff :
    R.Birth y b n r ↔ Mem (blockObj h y) (d.span l n) ∧ Mem (t.labelObj b) (d.span l n) ∧
      t.Initial (d.span l n) (G n) (untilAt h l (obj h n)) (blockObj h y) (t.labelObj b)
        (obj h r) := by
  rw [Birth, p.births, t.initial_iff, and_iff_right (d.span_tick l n (obj_cut h r))]

theorem birth_total (n : StrictCofinalityIndex β) (y : Block β) (b : Set.Iio ρ)
    (hy : Mem (blockObj h y) (R.step n).bound) (hb : Mem (t.labelObj b) (R.step n).bound) :
    ∃ r, r ≤ n ∧ R.Birth y b n r := by
  rw [p.bound] at hy hb
  obtain ⟨j, le, eq⟩ := until_tick h l n
  obtain ⟨r, lt, a⟩ := t.initial_exists (d.span l n) (G n) j (blockObj h y) (t.labelObj b)
  exact ⟨r, lt.trans le, p.birth_iff.mpr ⟨hy, hb, eq.symm ▸ a⟩⟩

theorem birth_mem (v : R.Birth y b n r) :
    Mem (blockObj h y) (R.step n).bound ∧ Mem (t.labelObj b) (R.step n).bound ∧ r ≤ n := by
  obtain ⟨my, mb, a⟩ := p.birth_iff.mp v
  rw [p.bound]
  refine ⟨my, mb, ?_⟩
  obtain ⟨j, le, eq⟩ := until_tick h l n
  rw [eq] at a
  rcases a with ⟨_, z⟩ | ⟨_, e | ⟨m, _⟩, _⟩
  · rw [(eq_zero h _).mp z]
    exact show (0 : Ordinal.{u}) ≤ n.val from zero_le
  · exact ((obj_eq h _ _).mp e).le.trans le
  · exact ((obj_mem h _ _).mp m).le.trans le

theorem birth_unique (v : R.Birth y b n r) (w : R.Birth y b n s) : r = s := by
  have e := (p.birth_iff.mp v).2.2
  have f := (p.birth_iff.mp w).2.2
  rcases e with ⟨m, a⟩ | ⟨m, b, p'⟩ <;> rcases f with ⟨l, c⟩ | ⟨l, d, q⟩
  · exact (obj_eq h _ _).mp (a.trans c.symm)
  · exact (l m).elim
  · exact (m l).elim
  · exact le_antisymm (le_of_not_gt (fun lt => p' _ ((obj_mem h _ _).mpr lt) d))
      (le_of_not_gt (fun lt => q _ ((obj_mem h _ _).mpr lt) b))

theorem birth_eq (v : R.Birth y b n r) :
    t.birth (R.step n) (blockObj h y) (t.labelObj b) = obj h r := by
  unfold Labels.birth
  refine lookup_eq h (in_dom h l r) v ?_
  intro x hx w
  obtain ⟨s, rfl⟩ := of_cut h hx
  exact (obj_eq h _ _).mpr (p.birth_unique w v)

theorem bit_iff (u : R.Metadata) : R.Bit y b n ↔ ∃ q, R.Chosen y b n q := by
  constructor
  · rintro ⟨_, q, w, _⟩
    exact ⟨q, w⟩
  · rintro ⟨q, w⟩
    obtain ⟨hy, _, hb, _⟩ := (t.chosen_iff (u.bound n)).mp w
    obtain ⟨r, _, v⟩ := p.birth_total _ _ _ hy hb
    exact ⟨r, q, w, v⟩

end Lifetimes

end

end OrdinalRecursion.Long.Run
