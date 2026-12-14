module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Decisions

namespace OrdinalRecursion.Long.Labels

@[expose] public section

open Order Ordinal ZFSet Decision

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β} (t : Labels h l ρ)
  {u : Input β} {j x y b q r F : Obj β}

theorem inner_solves (c : Cut (projectum β) u.bound) (j y : Obj β) :
    Solves (t.InnerRule u j y) u.bound u.bound (t.innerTable u j y) :=
  solves h l c (t.bounded_innerRule (Input.simple_const u) (Term.param j).simple
    (Term.param y).simple (Term.coord 0).simple (Term.coord 1).simple (Term.coord 2).simple)

theorem outer_solves (c : Cut (projectum β) u.bound) (j : Obj β) :
    Solves (t.OuterRule u j) u.bound u.bound (t.outerTable u j) :=
  solves h l c (t.bounded_outerRule (Input.simple_const u) (Term.param j).simple
    (Term.coord 0).simple (Term.coord 1).simple (Term.coord 2).simple)

theorem agrees_cut (u : Input β) (y b F : Obj β) :
    t.Agrees u y b (cut b F) ↔ t.Agrees u y b F := by
  unfold Agrees
  apply forall_congr'
  intro a
  apply forall_congr'
  intro m
  simp only [cut_row, and_iff_right m]

theorem blocked_cut (u : Input β) (y F : Obj β) :
    t.Blocked u y (cut y F) ↔ t.Blocked u y F := by
  unfold Blocked
  apply and_congr_right
  intro _
  apply exists_congr
  intro x
  apply and_congr_right
  intro m
  simp only [cut_row, and_iff_right m]

theorem inner_iff (c : Cut (projectum β) u.bound) :
    RowAt (t.innerTable u j y) b q ↔ Mem b u.bound ∧
      t.Allowed u y b (t.innerTable u j y) ∧ First u.bound (t.Fits u j y b) q := by
  have e := t.inner_solves c j y
  by_cases m : Mem b u.bound
  · rw [e.row m, and_iff_right m]
    unfold InnerRule Allowed
    rw [t.agrees_cut]
    exact and_iff_right_of_imp fun p => p.2.1
  · exact iff_of_false (fun p => m (e.1.row p).1) (fun p => m p.1)

theorem chosen_iff (c : Cut (projectum β) u.bound) :
    t.Chosen u j y b q ↔ Mem y u.bound ∧ t.Active u y (t.outerTable u j) ∧
      Mem b u.bound ∧ t.Allowed u y b (t.innerTable u j y) ∧ First u.bound (t.Fits u j y b) q := by
  rw [Chosen, t.inner_iff c]

theorem outer_iff (c : Cut (projectum β) u.bound) :
    RowAt (t.outerTable u j) y q ↔ ∃ b, t.Chosen u j y b q := by
  have e := t.outer_solves c j
  constructor
  · intro a
    have m := (e.1.row a).1
    obtain ⟨_, p, b, _, r⟩ := (e.row m).mp a
    unfold Active at p
    rw [t.blocked_cut] at p
    exact ⟨b, m, p, r⟩
  · rintro ⟨b, m, p, r⟩
    obtain ⟨a, d⟩ := (t.inner_solves c j y).1.row r
    refine (e.row m).mpr ⟨d, ?_, b, a, r⟩
    rwa [Active, t.blocked_cut]

theorem blocked_iff (c : Cut (projectum β) u.bound) :
    t.Blocked u y (t.outerTable u j) ↔ ρ < theta β ∧
      ∃ x, Mem x y ∧ ∃ b q, t.Chosen u j x b q ∧ t.BlockLarge u u.level q y := by
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨x, m, q, _, a, g⟩
    obtain ⟨b, p⟩ := (t.outer_iff c).mp a
    exact ⟨x, m, b, q, p, g⟩
  · rintro ⟨x, m, b, q, a, g⟩
    have p := (t.outer_iff c).mpr ⟨b, a⟩
    exact ⟨x, m, q, ((t.outer_solves c j).1.row p).2, p, g⟩

theorem chosen_eligible (c : Cut (projectum β) u.bound)
    (a : t.Chosen u j y b q) : u.Eligible y b q :=
  ((t.chosen_iff c).mp a).2.2.2.2.2.1.1

theorem chosen_unique (c : Cut (projectum β) u.bound)
    (a : t.Chosen u j y b q) (e : t.Chosen u j y b r) : q = r :=
  ((t.chosen_iff c).mp a).2.2.2.2.unique h c ((t.chosen_iff c).mp e).2.2.2.2

theorem chosen_agrees (c : Cut (projectum β) u.bound) (m : t.AboveKappa)
    (a : t.Chosen u j y b q) : t.Agrees u y b (t.innerTable u j y) :=
  ((t.chosen_iff c).mp a).2.2.2.1.elim (fun e => e.2) (fun e => (e.1 m).elim)

theorem chosen_small (c : Cut (projectum β) u.bound) (m : t.AboveKappa)
    (a : t.Chosen u j y b q) :
    ¬u.Big q u.dst (Eval.tag h 2) y b u.time (zeroObj h) j :=
  ((t.chosen_iff c).mp a).2.2.2.2.2.1.2 m

theorem choose (c : Cut (projectum β) u.bound) (my : Mem y u.bound)
    (a : t.Active u y (t.outerTable u j)) (mb : Mem b u.bound)
    (v : t.Allowed u y b (t.innerTable u j y)) (mq : Mem q u.bound)
    (p : t.Fits u j y b q) : ∃ r, t.Chosen u j y b r := by
  obtain ⟨r, g, _⟩ := first_of_exists h c (P := t.Fits u j y b) ⟨q, mq, p⟩
  exact ⟨r, (t.chosen_iff c).mpr ⟨my, a, mb, v, g⟩⟩

theorem marked_decision (m : t.AboveKappa)
    (my : Mem y u.bound) (a : t.Active u y (t.outerTable u j)) (mb : Mem b u.bound)
    (v : t.Agrees u y b (t.innerTable u j y)) (mq : Mem q u.bound) (p : u.Eligible y b q) :
    (∃ r, t.Chosen u j y b r) ∨ t.ToHit u j y b q := by
  by_cases yes : ∃ r, t.Chosen u j y b r
  · exact .inl yes
  · exact .inr ⟨my, mb, mq, a, m, v, p, fun ⟨r, _, e⟩ => yes ⟨r, my, a, e⟩⟩

theorem hit_not_chosen (c : Cut (projectum β) u.bound)
    (p : t.ToHit u j y b q) (a : t.Chosen u j y b r) : False :=
  p.2.2.2.2.2.2.2 ⟨r, ((t.inner_solves c j y).1.row a.2.2).2, a.2.2⟩

theorem hit_large (c : Cut (projectum β) u.bound) (a : t.ToHit u j y b q) :
    u.Big q u.dst (Eval.tag h 2) y b u.time (zeroObj h) j := by
  by_contra g
  obtain ⟨my, mb, mq, p, m, v, e, no⟩ := a
  obtain ⟨r, s⟩ := t.choose c my p mb (.inl ⟨m, v⟩) mq (q := q) ⟨e, fun _ => g⟩
  exact no ⟨r, ((t.inner_solves c j y).1.row s.2.2).2, s.2.2⟩

theorem changing_decision (c : Cut (projectum β) u.bound) (m : ¬t.AboveKappa)
    (my : Mem y u.bound) (a : t.Active u y (t.outerTable u j)) (mb : Mem b u.bound)
    (mq : Mem q u.bound) (p : u.Eligible y b q) :
    ∃ x r, (Mem x b ∨ x = b) ∧ t.Chosen u j y x r := by
  let P := fun x => ∃ r, Mem r u.bound ∧ u.Eligible y x r
  obtain ⟨x, ⟨mx, ⟨k, mk, e⟩, no⟩, _⟩ := first_of_exists h c (P := P) ⟨b, mb, q, mq, p⟩
  have v : t.Allowed u y x (t.innerTable u j y) :=
    .inr ⟨m, fun z mz r mr g => no z mz ⟨r, mr, g⟩⟩
  obtain ⟨r, t'⟩ := t.choose c my a mx v mk (q := k) ⟨e, fun g => (m g).elim⟩
  refine ⟨x, r, ?_, t'⟩
  have tr := (isOrdinal_toZFSet (projectum β)).isTransitive
  rcases OrderType.compare h (tr.mem_trans mx c) (tr.mem_trans mb c) with lt | eq | lt
  · exact .inl lt
  · exact .inr eq
  · exact (no b lt ⟨q, mq, p⟩).elim

end
end OrdinalRecursion.Long.Labels
