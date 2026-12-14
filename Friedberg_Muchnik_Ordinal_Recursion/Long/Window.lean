module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.SlotBound
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Slots
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Reserve

@[expose] public section

namespace OrdinalRecursion.Long
open Order Ordinal Schedule High

universe u
variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {L : ObjRel4 β} {O : ObjRel4 β} {T : Ordinal.{u} → Ordinal.{u}}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}

variable (h : IsSuccLimit β) (l : CofBelow β) {U N : Γ → Obj β}

noncomputable def window (c : Obj β) :=
  branch (Mem (domain h l) c) c (domain h l)

theorem simple_window (e : Simple v U) : Simple v (fun w => window h l (U w)) :=
  simple_branch ((Term.param (domain h l)).simple.mem e) e (Term.param _).simple

noncomputable def prev (n : Obj β) := lookup h n (fun j => SuccessorGraph j n)

theorem simple_prev (e : Simple v N) : Simple v (fun w => prev h (N w)) := by
  have a := Term.last (v := v)
  have b := Term.last (v := Bind v)
  exact Simple.lookup h e ((a.simple.mem e.lift).conj
    ((a.simple.ball (b.simple.mem e.lift.lift)).conj
      (e.lift.ball ((b.simple.eq a.lift.simple).disj (b.simple.mem a.lift.simple)))))

theorem prev_eq {n m : StrictCofinalityIndex β} (e : next h n = m) :
    prev h (obj h m) = obj h n := by
  have g := (successor_at h n m).mpr e.symm
  apply lookup_eq h g.1 g
  intro z hz s
  obtain ⟨i, _, rfl⟩ := (Schedule.within h).1 hz
  rw [Short.next_injective h (((successor_at h i m).1 s).symm.trans e.symm)]

noncomputable def untilAt (n : Obj β) :=
  branch (Reserve h l n) (prev h n) n

theorem simple_until (e : Simple v N) : Simple v (fun w => untilAt h l (N w)) :=
  simple_branch (reserve_test h l e) (simple_prev h e) e

theorem primary_until {x : Obj β} (a : Primary h l x) : untilAt h l x = x := by
  have p : ¬Reserve h l x := fun s => zero_ne_one h (a.2.symm.trans s.2)
  simp [untilAt, branch, p]

theorem reserve_until {n m : StrictCofinalityIndex β} {i : Bool} (a : Slots h l i n m) :
    untilAt h l (obj h m) = obj h n := by
  have e := a.stages h l
  simp [untilAt, branch, e.2.2.1, prev_eq h e.2.2.2.2]

theorem until_tick (n : StrictCofinalityIndex β) :
    ∃ j, j ≤ n ∧ untilAt h l (obj h n) = obj h j := by
  by_cases f : Reserve h l (obj h n)
  · have a : ∃ i, source h l (obj h n) = boolObj h i := by
      rw [source_eq h l f.1]
      exact f.1.2.elim (fun e => ⟨false, e⟩) (fun e => ⟨true, e⟩)
    obtain ⟨i, e⟩ := a
    obtain ⟨j, s⟩ := (reserve_iff h l).2 ⟨f, e⟩
    have q := (s.stages h l).2.2.2.2
    exact ⟨_, (next_gt h j).le.trans_eq q, reserve_until h l s⟩
  · exact ⟨n, le_rfl, by simp [untilAt, branch, f]⟩

namespace Displays
variable {h} (d : Displays h) (l : CofBelow β) {x : Obj β} {n m : StrictCofinalityIndex β}

noncomputable def span (n : StrictCofinalityIndex β) := window h l (d.cut n)

theorem span_iff (n : StrictCofinalityIndex β) :
    Mem x (d.span l n) ↔ Cut (max (kappa β) (d.u n.val)) x := by
  have e : Mem (domain h l) (d.cut n) ↔ kappa β < d.u n.val := cut_point h _
  by_cases a : kappa β < d.u n.val
  · rw [span, window, branch, ite_eq_left (e.2 a), max_eq_right a.le]
    rfl
  · rw [span, window, branch, ite_eq_right (mt e.1 a), max_eq_left (le_of_not_gt a)]
    rfl

theorem span_width (s : kappa β < theta β) (n : StrictCofinalityIndex β) :
    Cut (Batch.width β) (d.span l n) := by
  have b : max (kappa β) (d.u n.val) < Batch.width β := by
    unfold Batch.width
    split
    · exact max_lt (Short.kappa_lt_projectum h l) (d.bounds.graph.maps _ n.property)
    · next e =>
      exact max_lt (s.trans_le (le_of_not_gt e)) (d.bounds.fixed (le_of_not_gt e) _ n.property)
  rw [span, window, branch]
  split
  · exact (cut_point h _).2 ((le_max_right _ _).trans_lt b)
  · exact (cut_point h _).2 ((le_max_left _ _).trans_lt b)

theorem span_small (s : kappa β < theta β) (n : StrictCofinalityIndex β) :
    Cut (projectum β) (d.span l n) :=
  slots_small h (d.span_width l s n)

theorem span_mono (p : n ≤ m) (a : Mem x (d.span l n)) : Mem x (d.span l m) :=
  (d.span_iff l m).2 (toZFSet_subset_toZFSet_iff.2
    (max_le_max le_rfl (d.bounds.mono n.property m.property p)) ((d.span_iff l n).1 a))

theorem span_below (s : kappa β < theta β) (p : Mem x (d.span l n)) : Cut (theta β) x :=
  toZFSet_subset_toZFSet_iff.2 (max_le s.le (d.bounds.le _ n.property)) ((d.span_iff l n).1 p)

theorem span_tick (n : StrictCofinalityIndex β) (p : Cut (kappa β) x) : Mem x (d.span l n) :=
  (d.span_iff l n).2 (toZFSet_subset_toZFSet_iff.2 (le_max_left _ _) p)

theorem span_cut (n : StrictCofinalityIndex β) (p : Mem x (d.cut n)) : Mem x (d.span l n) :=
  (d.span_iff l n).2 (toZFSet_subset_toZFSet_iff.2 (le_max_right _ _) p)

end Displays

end OrdinalRecursion.Long
