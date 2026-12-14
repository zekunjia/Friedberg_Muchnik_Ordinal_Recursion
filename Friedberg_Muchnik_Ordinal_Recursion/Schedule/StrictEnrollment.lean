module

public import Friedberg_Muchnik_Ordinal_Recursion.Display.Cutoffs
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.EqualEnrollment

@[expose] public section

namespace OrdinalRecursion.Schedule

open Order Ordinal ZFSet Display

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β)

theorem strict_enrollment (l : CofBelow β) (s : theta β < kappa β) :
    Nonempty (Enrollment h) := by
  classical
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  obtain ⟨tβ, P, n, e⟩ := theta_spec h (names h)
  obtain ⟨B, D, c⟩ := n.value_certificate h l
  obtain ⟨f, m, inc, cof⟩ := increasing_cofinal h l
  let bound := fun t : StrictCofinalityIndex β => point h ((m.maps _ t.property).trans_le m.cod)
  have atB (t : StrictCofinalityIndex β) (x : Obj β) :
      Graph (kappa β) f (obj h t) x ↔ x = bound t :=
    ⟨fun w => (m.total h _ (obj_cut h t)).unique w ⟨_, t.property, rfl, rfl⟩,
      fun w => w.symm ▸ (show Graph (kappa β) f (obj h t) (bound t) from
        ⟨_, t.property, rfl, rfl⟩)⟩
  let yes := fun j b t x => b = zeroObj h ∧ ∃ y, Graph (kappa β) f t y ∧
    ∃ k, Shown B j y k ∧ D k x
  let no := fun j b t => b ≠ zeroObj h ∨ ∃ y, Graph (kappa β) f t y ∧
    Cut (projectum β) y ∧ Blank B j y
  let en := fun j b t : StrictCofinalityIndex β => b = start h ∧ ∃ k, Shown B (obj h j) (bound t) k
  have pick (j : StrictCofinalityIndex β) : ∃ x, ∀ y, P (obj h j) y → x = y := by
    by_cases q : ∃ y, P (obj h j) y
    · obtain ⟨x, hx⟩ := q
      exact ⟨x, fun _ => e.single _ _ _ hx⟩
    exact ⟨zeroObj h, fun y hy => (q ⟨y, hy⟩).elim⟩
  choose desc hd using pick
  refine ⟨⟨theta β, s.le, theta_mCardinal h l, omega_le_theta h, yes, no, ?_, ?_, en,
    fun j _ => desc j, ?_, ?_, ?_, ?_, .inr ⟨rfl, s, fun _ _ _ a => a.1⟩⟩⟩
  · have t := @Term.coord (Obj β) 4
    have z := Bounded.eq (R := Mem) (t 1) (.param (zeroObj h))
    have g := m.strict.apply (t 2).lift .last
    have x := Bounded.mem (R := Mem) (Term.last (v := Bind (coords (α := Obj β) 4)))
      Term.last.lift
    have a := SigmaTwo.rejection (c.bad.apply (t 0).lift.lift .last)
    exact (SigmaOne.strict (.matrix z)).conj (g.conj
      (((SigmaOne.strict (.matrix x)).conj a).conj
        (c.read.apply .last (t 3).lift.lift).strict).ex).ex
  · have t := @Term.coord (Obj β) 3
    have z := Bounded.eq (R := Mem) (t 1) (.param (zeroObj h))
    exact (SigmaOne.strict (.matrix z.neg)).disj
      ((m.strict.apply (t 2).lift .last).conj
        ((blank_strict h l c.bad).apply (t 0).lift .last)).ex
  · intro j b t x _
    unfold yes en
    simp only [eq_zero, atB, exists_eq_left]
    constructor
    · rintro ⟨z, k, w, d⟩
      exact ⟨⟨z, k, w⟩, hd j x (c.sound _ _ _ w.2 d)⟩
    · rintro ⟨⟨z, k, w⟩, rfl⟩
      obtain ⟨v, d⟩ := c.decodes _ _ w.2
      exact ⟨z, k, w, (hd j v (c.sound _ _ _ w.2 d)).symm ▸ d⟩
  · intro j b t _
    have cb : Cut (projectum β) (bound t) := (cut_point h _).2 (m.maps _ t.property)
    unfold no en
    simp only [ne_eq, eq_zero, atB, exists_eq_left, cb, true_and]
    constructor
    · rintro (ne | blank) ⟨z, k, w⟩
      · exact ne z
      · exact w.2 (blank k w.1)
    · intro off
      exact or_iff_not_imp_left.2 fun z k mem =>
        Classical.byContradiction fun fail => off ⟨not_not.1 z, k, mem, fail⟩
  · intro y
    obtain ⟨x, hx⟩ := e.onto y
    obtain ⟨i, hi, rfl⟩ := (cut_iff h tβ _).1 (e.domain _ _ hx)
    obtain ⟨t, ht, k, hk⟩ := eventually h c m cof hx
    refine ⟨⟨i, hi.trans s⟩, start h, ⟨t, ht⟩, hi, hd _ _ hx, ?_⟩
    intro v hv
    exact ⟨rfl, k, shown_mono _ _ _ _ (toZFSet_subset_toZFSet_iff.2 (inc ht v.property hv)) hk⟩
  · exact fun _ _ => ⟨start h, start h, fun _ _ _ a => a.1.le⟩

theorem enrollment (l : CofBelow β) (s : theta β ≤ kappa β) (C : Catalog h) :
    Nonempty (Enrollment h) := by
  rcases s.eq_or_lt with t | t
  · exact equal_enrollment h l t C
  · exact strict_enrollment h l t

end OrdinalRecursion.Schedule
