module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Eligibility
import Mathlib.Tactic.FinCases

@[expose] public section

namespace OrdinalRecursion.HighOrdinal

universe u

open High (simple_field simple_fst simple_snd simple_matrix)

open Balanced renaming isLimit → limit

variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x d r L X Y : Γ → Obj β}
  {p : Predicate β}

theorem simple_witness (hr : Simple v r) : Simple v (fun w => witness (r w)) :=
  Eval.simple_pair (Eval.simple_pair (simple_field 0 hr) (simple_field 1 hr)) (simple_field 3 hr)

variable [Balanced β]

theorem bounded_side (i : Bool) (hr : Simple v r) :
    Bounded Mem v (fun w => side (r w) = i) := by
  have t := (simple_field 2 hr).eq (Term.param zero).simple
  cases i
  · exact t.neg.congr fun w => by simp [side]
  · exact t.congr fun w => by simp [side]

theorem bounded_equal (hd : Simple v d) (hr : Simple v r) :
    Bounded Mem v (fun w => side (d w) = side (r w)) := by
  apply (((bounded_side false hd).conj (bounded_side false hr)).disj
    ((bounded_side true hd).conj (bounded_side true hr))).congr
  intro w
  cases side (d w) <;> cases side (r w) <;> simp

theorem bounded_valid (t : Simple v L) (hr : Simple v r) :
    Bounded Mem v (fun w => Valid (L w) (r w)) := by
  have a := simple_matrix program_bounded (simple_field 8 hr)
    (Eval.simple_pair (simple_field 9 hr) (simple_field 1 hr)) (simple_field 7 hr)
  have cut := Bounded.cut limit (block_le.trans (sigmaOneCof_le limit)) (@Term.coord (Obj β) 1 0)
  have h : Bounded Mem v (fun w => Cut (kappa β) (High.field 0 (r w))) := by
    refine cut.subst_simple (f := fun w => ![High.field 0 (r w)]) ?_
    rintro _ ⟨i, rfl⟩
    rw [Subsingleton.elim i 0]
    exact simple_field 0 hr
  have v' := bounded_eligible t (simple_field 10 hr) (simple_field 8 hr)
  refine a.conj (h.conj (Bounded.conj ?_ v'))
  apply Bounded.subst_simple (split_spec (β := β)).1
    (f := fun w => ![High.field 0 (r w), High.field 2 (r w), block (r w), zero, splitProof (r w)])
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact simple_field 0 hr
  · exact simple_field 2 hr
  · exact simple_field 10 hr
  · exact (Term.param zero).simple
  · exact simple_field 11 hr

theorem bounded_test (hr : Simple v r) : Bounded Mem v (fun w => IsTest (r w)) :=
  (simple_field 9 hr).eq (Term.param zero).simple

omit [Balanced β] in
theorem bounded_computation (hp : Checked p) (hr : Simple v r) :
    Bounded Mem v (fun w => p ![High.field 1 (r w), witness (r w),
      High.field 4 (r w), High.field 5 (r w), High.field 6 (r w)]) := by
  apply Bounded.subst_simple hp
    (f := fun w => ![High.field 1 (r w), witness (r w),
      High.field 4 (r w), High.field 5 (r w), High.field 6 (r w)])
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact simple_field 1 hr
  · exact simple_witness hr
  · exact simple_field 4 hr
  · exact simple_field 5 hr
  · exact simple_field 6 hr

omit [Balanced β] in
theorem bounded_higher (hd : Simple v d) (hr : Simple v r) :
    Bounded Mem v (fun w => Higher (d w) (r w)) :=
  (simple_field 0 hd).mem (simple_field 0 hr)

omit [Balanced β] in
theorem bounded_same (hd : Simple v d) (hr : Simple v r) :
    Bounded Mem v (fun w => Same (d w) (r w)) :=
  ((simple_field 0 hd).eq (simple_field 0 hr)).conj
    ((simple_field 8 hd).eq (simple_field 8 hr))

theorem bounded_entry (i : Bool) (hX : Simple v X) (hx : Simple v x) :
    Bounded Mem v (fun w => Entry (X w) i (x w)) :=
  hX.bex ((bounded_test Term.last.simple).conj ((bounded_side i Term.last.simple).conj
    ((simple_witness Term.last.simple).eq hx.lift)))

theorem bounded_opposite (hX : Simple v X) (hr : Simple v r) (hx : Simple v x) :
    Bounded Mem v (fun w => Entry (X w) (!side (r w)) (x w)) := by
  have b := (bounded_equal Term.last.simple hr.lift).neg
  have t : Bounded Mem (Bind v) (fun w => side w.2 = !side (r w.1)) := by
    apply b.congr
    intro w
    cases side w.2 <;> cases side (r w.1) <;> simp
  exact hX.bex ((bounded_test Term.last.simple).conj
    (t.conj ((simple_witness Term.last.simple).eq hx.lift)))

theorem bounded_negative (hX : Simple v X) (hr : Simple v r) :
    Bounded Mem v (fun w => Negative (X w) (r w)) :=
  (simple_field 5 hr).ball (bounded_opposite hX.lift hr.lift Term.last.simple).neg

theorem bounded_ready (hp : Checked p) (hL : Simple v L) (hX : Simple v X) (hr : Simple v r) :
    Bounded Mem v (fun w => Ready p (L w) (X w) (r w)) := by
  have hpos := (simple_field 4 hr).ball (bounded_opposite hX.lift hr.lift Term.last.simple)
  have t := Term.last (v := v)
  have lock := hX.ball (Bounded.implies (bounded_higher t.simple hr.lift)
    ((simple_witness hr.lift).mem (simple_field 5 t.simple)).neg)
  have old := hX.ball (Bounded.implies (bounded_same t.simple hr.lift)
    (bounded_negative hX.lift t.simple).neg)
  have real := (bounded_test hr).conj ((bounded_computation hp hr).conj
    (hpos.conj ((bounded_negative hX hr).conj (lock.conj old))))
  have prot := (bounded_test hr).neg.conj (((simple_field 5 hr).eq (simple_field 1 hr)).conj
    (hX.ball (bounded_same t.simple hr.lift).neg))
  exact (bounded_valid hL hr).conj (real.disj prot)

theorem bounded_win (hp : Checked p) (hL : Simple v L) (hX : Simple v X) (hr : Simple v r) :
    Bounded Mem v (fun w => Win p (L w) (X w) (r w)) :=
  (hr.mem hL).conj ((bounded_ready hp hL hX hr).conj (hL.ball
    (Bounded.implies (bounded_ready hp hL.lift hX.lift Term.last.simple)
      (bounded_higher Term.last.simple hr.lift).neg)))

def Update (p : Predicate β) (L X Y : Obj β) : Prop :=
  (∀ r, Mem r Y → Win p L X r) ∧ (∀ r, Mem r L → Win p L X r → Mem r Y)

theorem update_iff {L X Y : Obj β} :
    Update p L X Y ↔ ∀ r, Mem r Y ↔ Win p L X r :=
  ⟨fun h r => ⟨h.1 r, fun g => h.2 r g.1 g⟩,
    fun h => ⟨fun r => (h r).1, fun r _ => (h r).2⟩⟩

theorem bounded_update (hp : Checked p) (hL : Simple v L) (hX : Simple v X) (hY : Simple v Y) :
    Bounded Mem v (fun w => Update p (L w) (X w) (Y w)) := by
  have g := bounded_win hp hL.lift hX.lift Term.last.simple
  exact (hY.ball g).conj (hL.ball (Bounded.implies g (hY.lift.mem_term .last)))

theorem update_exists (hp : Checked p) (L X : Obj β) : ∃! Y, Update p L X Y := by
  have r := @Term.coord (Obj β) 1 0
  have b := bounded_win hp (Term.param L).simple (Term.param X).simple r.simple
  obtain ⟨Y, g⟩ := Bounded.separate (p := Win p L X) b L
  have h : Update p L X Y := update_iff.2 fun t =>
    (g t).trans ⟨And.right, fun e => ⟨e.1, e⟩⟩
  exact ⟨_, h, fun Y hy => obj_ext fun t =>
    (update_iff.1 hy t).trans (update_iff.1 h t).symm⟩

end OrdinalRecursion.HighOrdinal

end
