module

public import Friedberg_Muchnik_Ordinal_Recursion.Decision.Greedy
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Actions
import Mathlib.Tactic.FinCases

@[expose] public section

namespace OrdinalRecursion.Regular

open Ordinal Order
open High (simple_field simple_snd simple_matrix)

universe u
variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {r t x y L H M a : Γ → Obj β}

theorem allBits {P : Γ → Bool → Prop} (b : ∀ i, Bounded Mem v (fun w => P w i)) :
    Bounded Mem v (fun w => ∀ i, P w i) :=
  ((b false).conj (b true)).congr fun _ => Bool.forall_bool.symm

theorem someBit {P : Γ → Bool → Prop} (b : ∀ i, Bounded Mem v (fun w => P w i)) :
    Bounded Mem v (fun w => ∃ i, P w i) :=
  ((b false).disj (b true)).congr fun _ => Bool.exists_bool.symm

theorem simple_add (i : Bool) (hr : Simple v r) :
    Simple v (fun w => add (r w) i) := simple_field _ hr

theorem simple_keep (i : Bool) (hr : Simple v r) :
    Simple v (fun w => keep (r w) i) := simple_field _ hr

theorem simple_key (h : IsSuccLimit β) (b i : Bool) (hx : Simple v x) (hy : Simple v y) :
    Simple v (fun w => key h b i (x w) (y w)) :=
  Eval.simple_pair (Term.param (Eval.pair (boolObj h b) (boolObj h i))).simple
    (Eval.simple_pair hx hy)

theorem bounded_good (h : IsSuccLimit β) (pp : projectum β < β) (hr : Simple v r) :
    Bounded Mem v (fun w => Good (r w)) := by
  have D := (Term.param (v := v) (point h pp)).simple
  have a := simple_field 0 hr
  have b := simple_field 2 hr
  have x := (Term.last (v := v)).simple
  have cut := (a.lift.mem x).conj (x.mem b.lift)
  unfold Good
  refine (a.mem D).conj ((b.mem D).conj (allBits ?_))
  intro i
  have k := simple_keep i hr
  exact ((simple_add i hr).ball ((a.lift.mem x).conj
    ((x.mem b.lift).conj (x.mem k.lift).neg))).conj (k.ball cut)

theorem bounded_harm (hr : Simple v r) (ht : Simple v t) :
    Bounded Mem v (fun w => Harm (r w) (t w)) := by
  unfold Harm
  refine someBit ?_
  intro i
  exact (simple_add i hr).bex (Term.last.simple.mem (simple_keep i ht).lift)

theorem bounded_conflict (hr : Simple v r) (ht : Simple v t) :
    Bounded Mem v (fun w => Conflict (r w) (t w)) :=
  ((simple_field 0 hr).eq (simple_field 0 ht)).conj
    (((simple_field 1 hr).eq (simple_field 1 ht)).disj
      ((bounded_harm hr ht).disj (bounded_harm ht hr)))

theorem local_conflict : Greedy.LocalConflict (@Conflict β) :=
  bounded_conflict (Term.coord 0).simple (Term.coord 1).simple

theorem bounded_acts (m : Simple v M) (hr : Simple v r) :
    Bounded Mem v (fun w => Acts (M w) (r w)) := by
  have t := (Term.last (v := v)).simple
  have d := (simple_field 0 hr).lift
  exact (hr.mem m).conj (m.ball (((simple_field 0 t).mem d).implies ((simple_field 2 t).mem d)))

theorem bounded_already (i : Bool) (g : Simple v H) (hx : Simple v x) :
    Bounded Mem v (fun w => Already (H w) i (x w)) := by
  have m := simple_snd (Term.last (v := v)).simple
  have q := (Term.last (v := Bind v)).simple
  exact g.bex (m.bex ((bounded_acts m.lift q).conj (hx.lift.lift.mem (simple_add i q))))

theorem bounded_fresh (g : Simple v H) (hr : Simple v r) :
    Bounded Mem v (fun w => Fresh (H w) (r w)) := by
  have m := simple_snd (Term.last (v := v)).simple
  have q := (Term.last (v := Bind v)).simple
  have d := (simple_field 0 hr).lift.lift
  have low := ((simple_field 0 q).mem d).implies ((simple_field 2 q).mem d)
  unfold Fresh
  refine (allBits ?_).conj (g.ball (m.ball (low.conj (bounded_conflict hr.lift.lift q).neg)))
  intro i
  exact (simple_keep i hr).ball (bounded_already i g.lift Term.last.simple).neg

namespace Setting

variable (s : Setting β)

theorem bounded_auxiliary (i : Bool) (hr : Simple v r) (ha : Simple v a) :
    Bounded Mem v (fun w => s.Auxiliary (r w) (a w) i) := by
  have k := simple_key s.h false i (simple_field 0 ha) (Term.param (zeroObj s.h)).simple
  have m := Term.last.simple.mem (simple_field 1 ha).lift
  exact ((simple_field 1 hr).eq k).conj
    (((simple_add i hr).bex m).conj ((simple_keep i hr).bex m))

theorem bounded_test (ha : Simple v a) : Bounded Mem v
    (fun w => s.test ![High.field 1 (a w), High.field 4 (a w), High.field 5 (a w),
      High.field 6 (a w), High.field 7 (a w)]) := by
  refine s.testBounded.subst_simple
    (f := fun w => ![High.field 1 (a w), High.field 4 (a w), High.field 5 (a w),
      High.field 6 (a w), High.field 7 (a w)]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact simple_field 1 ha
  · exact simple_field 4 ha
  · exact simple_field 5 ha
  · exact simple_field 6 ha
  · exact simple_field 7 ha

theorem bounded_diagonal (i : Bool) (g : Simple v H) (hr : Simple v r) (ha : Simple v a) :
    Bounded Mem v (fun w => s.Diagonal (H w) (r w) (a w) i) := by
  have k := simple_key s.h true i (simple_field 0 ha) (simple_field 3 ha)
  have l := s.predicts.bounded.apply (simple_field 0 hr) (simple_field 3 ha)
  have x := (Term.last (v := v)).simple
  have d := x.mem (simple_field 0 hr).lift
  have u := x.mem (simple_field 3 ha).lift
  have b := x.mem (Term.param (point s.h s.projectum_lt)).simple
  have p := (simple_field 5 ha).ball ((d.conj u).disj
    ((bounded_already (!i) g.lift x).disj (x.mem (simple_add (!i) hr).lift)))
  have n := (simple_field 6 ha).ball ((d.conj u.neg).disj
    ((x.eq (simple_field 0 hr).lift).disj (b.neg.disj (x.mem (simple_keep (!i) hr).lift))))
  have e := (simple_field 4 ha).mem (simple_add i hr)
  exact ((simple_field 1 hr).eq k).conj (l.conj ((s.bounded_test ha).conj (e.conj (p.conj n))))

theorem bounded_purpose (l : Simple v L) (g : Simple v H) (hr : Simple v r) :
    Bounded Mem v (fun w => s.Purpose (L w) (H w) (r w)) := by
  have a := (Term.last (v := v)).simple
  have n := simple_matrix s.nameBounded (simple_field 0 a) (simple_field 1 a) (simple_field 2 a)
  have cond : Bounded Mem (Bind v)
      (fun w => ∃ i, s.Auxiliary (r w.1) w.2 i ∨ s.Diagonal (H w.1) (r w.1) w.2 i) := by
    refine someBit ?_
    intro i
    exact (s.bounded_auxiliary i hr.lift a).disj (s.bounded_diagonal i g.lift hr.lift a)
  exact l.bex (n.conj (((simple_field 0 a).mem (simple_field 0 hr).lift).conj cond))

theorem bounded_ready (l : Simple v L) (g : Simple v H) (hr : Simple v r) :
    Bounded Mem v (fun w => s.Ready (L w) (H w) (r w)) :=
  (bounded_good s.h s.projectum_lt hr).conj ((bounded_fresh g hr).conj (s.bounded_purpose l g hr))

end Setting

end OrdinalRecursion.Regular

end
