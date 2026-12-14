module

public import Friedberg_Muchnik_Ordinal_Recursion.Addresses.Wide
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.Enrollment

@[expose] public section

namespace OrdinalRecursion.Schedule

open Order Ordinal ZFSet Pairing Decision

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

noncomputable def domain : Obj β := point h (kappa_mCardinal h l).1

theorem in_domain {x : Obj β} :
    Mem x (domain h l) ↔ ∃ i : StrictCofinalityIndex β, x = obj h i := by
  exact ⟨of_cut h, by rintro ⟨i, rfl⟩; exact obj_cut h i⟩

theorem in_dom (i : StrictCofinalityIndex β) : Mem (obj h i) (domain h l) := obj_cut h i

theorem within {x : Obj β} {i : StrictCofinalityIndex β} :
    Mem x (obj h i) ↔ ∃ j : StrictCofinalityIndex β, j < i ∧ x = obj h j := by
  constructor
  · intro e
    obtain ⟨j, hj, rfl⟩ := (cut_iff h (i.property.trans_le (Approximation.cap h)).le x).1 e
    exact ⟨⟨j, hj.trans i.property⟩, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact (obj_mem h j i).2 hj

theorem reads_at (i j k : StrictCofinalityIndex β) :
    Reads (kappa β) (obj h i) (obj h j) (obj h k) ↔
    i = (stageClock h l).pair j k := by
  rw [obj, obj, obj, reads_point, and_iff_right (show i.val < kappa β from i.property)]
  exact ⟨fun e => Subtype.ext e.symm, fun e => (congrArg Subtype.val e).symm⟩

theorem successor_at (i j : StrictCofinalityIndex β) :
    SuccessorGraph (obj h i) (obj h j) ↔ j = next h i := by
  rw [successor_iff]
  change insert i.val.toZFSet i.val.toZFSet = j.val.toZFSet ↔ _
  rw [← toZFSet_add_one, ← succ_eq_add_one, toZFSet_injective.eq_iff]
  exact ⟨fun e => Subtype.ext e.symm, fun e => (congrArg Subtype.val e).symm⟩

namespace Finish

variable (F I : Obj β)

def After (j t v : Obj β) : Prop :=
  Mem t v ∧ ∃ i, Mem i j ∧ RowAt F v i

def First (j t v : Obj β) : Prop :=
  After F j t v ∧ ¬∃ u, Mem u v ∧ After F j t u

def Tail (j H t d : Obj β) : Prop :=
  (d = zeroObj h ∧ ¬∃ v, Mem v (domain h l) ∧ After F j t v) ∨
    ∃ v, Mem v (domain h l) ∧ First F j t v ∧
      ∃ i, Mem i j ∧ RowAt F v i ∧
        ∃ z, Mem z (domain h l) ∧ RowAt H i z ∧
          ∃ y, Mem y (domain h l) ∧ Reads (kappa β) z v y ∧ SuccessorGraph y d

def Rule (j H z : Obj β) : Prop :=
  ∃ t, Mem t (domain h l) ∧ RowAt F t j ∧
    ∃ y, Mem y (domain h l) ∧ Reads (kappa β) z t y ∧
      ∃ a, Mem a (domain h l) ∧ RowAt I j a ∧
        ∃ d, Mem d (domain h l) ∧ Reads (kappa β) y a d ∧ Tail h l F j H t d

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {j H t d u : Γ → Obj β}

theorem after_test (gj : Term v j) (gt : Term v t) (gu : Term v u) :
    Bounded Mem v (fun w => After F (j w) (t w) (u w)) :=
  (Bounded.mem gt gu).conj (gj.simple.bex (.rowAt (.param F) gu.lift .last))

theorem first_test (gj : Term v j) (gt : Term v t) (gu : Term v u) :
    Bounded Mem v (fun w => First F (j w) (t w) (u w)) :=
  (after_test F gj gt gu).conj (gu.simple.bex (after_test F gj.lift gt.lift .last)).neg

theorem tail_test (gj : Term v j) (gh : Term v H) (gt : Term v t) (gd : Term v d) :
    Bounded Mem v (fun w => Tail h l F (j w) (H w) (t w) (d w)) := by
  have a := Term.last (v := v)
  have i := Term.last (v := Bind v)
  have z := Term.last (v := Bind (Bind v))
  have m := (kappa_mCardinal h l).1
  have p := (Bounded.eq (R := Mem) gd (.param (zeroObj h))).conj
    ((Term.param (domain h l)).simple.bex (after_test F gj.lift gt.lift .last)).neg
  have b := (Term.param (domain h l)).simple.bex
    ((bounded_reads h m z.lift a.lift.lift.lift .last).conj
      (.successor .last gd.lift.lift.lift.lift))
  have c := (Term.param (domain h l)).simple.bex
    ((Bounded.rowAt gh.lift.lift.lift i.lift z).conj b)
  have e := gj.lift.simple.bex ((Bounded.rowAt (.param F) a.lift i).conj c)
  exact p.disj ((Term.param (domain h l)).simple.bex
    ((first_test F gj.lift gt.lift a).conj e))

end

theorem rule_test : LocalRule (Rule h l F I) := by
  have m := (kappa_mCardinal h l).1
  have c := @Term.coord (Obj β) 3
  have t := Term.last (v := coords (α := Obj β) 3)
  have y := Term.last (v := Bind (coords (α := Obj β) 3))
  have a := Term.last (v := Bind (Bind (coords (α := Obj β) 3)))
  have p := (Term.param (domain h l)).simple.bex
    ((bounded_reads h m y.lift.lift a.lift .last).conj
      (tail_test h l F (c 0).lift.lift.lift.lift (c 1).lift.lift.lift.lift t.lift.lift.lift .last))
  have q := (Term.param (domain h l)).simple.bex
    ((Bounded.rowAt (.param I) (c 0).lift.lift.lift a).conj p)
  have r := (Term.param (domain h l)).simple.bex
    ((bounded_reads h m (c 2).lift.lift t.lift y).conj q)
  exact (Term.param (domain h l)).simple.bex ((Bounded.rowAt (.param F) t (c 0).lift).conj r)

theorem solution :
    ∃ H, Solves (Rule h l F I) (domain h l) (domain h l) H :=
  (rule_test h l F I).exists h l
    (smallRows_of_bound ((kappa_le h).trans_lt l.2) (fun _ a => a)) (kappa_spec h).1

end Finish
end OrdinalRecursion.Schedule
