module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Archive

@[expose] public section

namespace OrdinalRecursion.Short
open Order Ordinal Schedule Addresses Single High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

open Pairing
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {n g k i r W d C x : Γ → Obj β}

include l in
theorem above_test (hr : Term v r) (hx : Term v x) :
    Bounded Mem v (fun w => Above h (r w) (x w)) := by
  exact (Term.param (domain h l)).simple.bex
    ((bounded_row h l (kappa_lt_projectum h l).le hx.lift .last).conj (.mem hr.lift .last))

noncomputable def tailSet (U r : Obj β) : Obj β :=
  (Bounded.separate (p := Above h r) (above_test h l (.param r) (.coord 0)) U).choose

theorem tail_eq (U r : Obj β) : Tail h U r (tailSet h l U r) :=
  (Bounded.separate (p := Above h r) (above_test h l (.param r) (.coord 0)) U).choose_spec

theorem simple_tail (hu : Term v W) (hr : Term v r) :
    Simple v (fun w => tailSet h l (W w) (r w)) :=
  hu.simple.of_filter (above_test h l hr.lift .last) (fun _ => tail_eq h l _ _)

noncomputable def testRow (r : Obj β) :=
  slice h l (kappa_lt_projectum h l).le (projectumObj h l) r

theorem testRow_eq (B : Base h l) (t : StrictCofinalityIndex β) :
    testRow h l (obj h t) = B.row t := by
  apply obj_ext
  intro x
  rw [testRow, mem_slice, B.read]
  exact and_iff_right_of_imp fun a => Addresses.within h l (kappa_lt_projectum h l).le (row_dom h a)

theorem simple_testRow (hr : Term v r) :
    Simple v (fun w => testRow h l (r w)) :=
  simple_slice h l (kappa_lt_projectum h l).le (Term.param (projectumObj h l)).simple hr

theorem width_test (hn : Term v n) (hu : Term v x) :
    Bounded Mem v (fun w => WidthAt h l (n w) (x w)) :=
  (Term.param (domain h l)).simple.bex ((Bounded.successor hn.lift .last).conj
    (bounded_reads h (kappa_mCardinal h l).1 hu.lift .last .last))

def Issue (n G k i r W d C : Obj β) : Prop :=
  ∃ u J, WidthAt h l n u ∧ Listed h l n G i r k u J ∧ C = Eval.quintuple d i W u J

theorem issue_test (hn : Term v n) (hg : Term v g) (hk : Term v k)
    (hi : Term v i) (hr : Term v r) (hw : Simple v W) (hd : Simple v d) (hc : Term v C) :
    SigmaOne Mem v (fun w => Issue h l (n w) (g w) (k w) (i w) (r w) (W w) (d w) (C w)) := by
  have u := Term.last (v := v)
  have p := width_test h l hn.lift.lift u.lift
  have q := listed_test h l hn.lift.lift hg.lift.lift hi.lift.lift hr.lift.lift
    hk.lift.lift u.lift Term.last
  have y := Eval.simple_pair hw.lift.lift (Eval.simple_pair u.lift.simple Term.last.simple)
  have a := Eval.simple_pair hd.lift.lift (Eval.simple_pair hi.lift.lift.simple y)
  exact (SigmaOne.matrix (p.conj (q.conj (hc.lift.lift.simple.eq a)))).ex.ex

section
variable {t : StrictCofinalityIndex β} {G a j b X data Y Z : Obj β}

theorem issue_iff : Issue h l (obj h t) G a j b X data Y ↔
    ∃ J, Listed h l (obj h t) G j b a (obj h (width h l t)) J ∧
      Y = Eval.quintuple data j X (obj h (width h l t)) J := by
  simp only [Issue, width_iff]
  constructor
  · rintro ⟨u, J, rfl, d, rfl⟩
    exact ⟨J, d, rfl⟩
  · rintro ⟨J, d, rfl⟩
    exact ⟨_, J, rfl, d, rfl⟩

theorem issue_exists (t : StrictCofinalityIndex β) (G a j b X data : Obj β) :
    ∃ Y, Issue h l (obj h t) G a j b X data Y := by
  obtain ⟨J, d⟩ := listed_exists h l (obj h t) G j b a (obj h (width h l t))
  exact ⟨_, (issue_iff h l).2 ⟨J, d, rfl⟩⟩

theorem Issue.unique (p : Issue h l (obj h t) G a j b X data Y)
    (q : Issue h l (obj h t) G a j b X data Z) : Y = Z := by
  obtain ⟨J, d, rfl⟩ := (issue_iff h l).1 p
  obtain ⟨K, e, rfl⟩ := (issue_iff h l).1 q
  rw [d.unique h l e]

end

end OrdinalRecursion.Short
