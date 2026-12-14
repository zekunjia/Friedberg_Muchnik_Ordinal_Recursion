module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Decisions
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Select
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Snapshot

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet Schedule High

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {X J D : Γ → Obj β} {U : Γ → Input β} {s x : Obj β}

theorem lookup_cut (h : IsSuccLimit β) (l : CofBelow β) (P : Obj β → Prop) :
    Cut (projectum β) (lookup h (projectumObj h l) P) := by
  unfold lookup
  split
  · next a => exact a.choose_spec.1.1
  · have z : zeroObj h = (ops h).empty := Subtype.ext toZFSet_zero
    rw [← z]
    exact (cut_point h h.pos).mpr (projectum_limit h).pos

noncomputable def keep (h : IsSuccLimit β) (l : CofBelow β) (x : Obj β) : Obj β :=
  lookup h (projectumObj h l) (fun y => y = x)

theorem simple_keep (h : IsSuccLimit β) (l : CofBelow β) (u : Simple v X) :
    Simple v (fun a => keep h l (X a)) :=
  Simple.lookup h (p := fun a y => y = X a) (Term.param _).simple (Term.last.simple.eq u.lift)

theorem keep_eq (h : IsSuccLimit β) (l : CofBelow β) (a : Cut (projectum β) x) :
    keep h l x = x :=
  lookup_eq h a rfl (fun _ _ p => p)

theorem keep_small (h : IsSuccLimit β) (l : CofBelow β) (x : Obj β) :
    Mem (keep h l x) (pool h l) := in_pool h l (lookup_cut h l _)

noncomputable def profile (t : Labels h l ρ) (s : Obj β) (u : Input β) (j : Obj β) : Snapshot β :=
  ⟨keep h l u.src, keep h l u.dst, keep h l u.primary, keep h l u.reserve,
    keep h l j, t.col u u.time,
   cube h s (fun y b _ => u.Visited y b),
   cube h s (fun y b r => RowAt u.births (Eval.pair y b) r),
   cube h s u.Candidate, cube h s (t.Chosen u j), cube h s (t.Assigned u j),
   cube h s (fun y _ _ => t.Closed u j y)⟩

theorem simple_profile (t : Labels h l ρ) (d : Simple v D) (u : Input.SimpleFields v U)
    (j : Simple v J) : Snapshot.SimpleFields v (fun w => profile t (D w) (U w) (J w)) := by
  have a := simple_fst (simple_fst (Term.last (v := v)).simple)
  have b := simple_snd (simple_fst (Term.last (v := v)).simple)
  have c := simple_snd (Term.last (v := v)).simple
  exact ⟨simple_keep h l u.src, simple_keep h l u.dst, simple_keep h l u.primary,
    simple_keep h l u.reserve, simple_keep h l j, t.simple_col u u.time,
    simple_cube h (P := fun w y b _ => (U w).Visited y b) d (u.lift.visited a b),
    simple_cube h (P := fun w y b r => RowAt (U w).births (Eval.pair y b) r)
      d (Short.simple_row u.births.lift (Eval.simple_pair a b) c),
    simple_cube h (P := fun w => (U w).Candidate) d (u.lift.candidate a b c),
    simple_cube h (P := fun w => t.Chosen (U w) (J w)) d (t.bounded_chosen u.lift j.lift a b c),
    simple_cube h (P := fun w => t.Assigned (U w) (J w)) d (t.bounded_assigned u.lift j.lift a b c),
    simple_cube h (P := fun w y _ _ => t.Closed (U w) (J w) y) d (t.bounded_closed u.lift j.lift a)⟩

namespace Profile

variable (t : Labels h l ρ) (u : Input β) (j : Obj β)
  {y b r q : Obj β}

theorem visits : Bounded Mem (coords 1) (fun w => OnCell (fun y b _ => u.Visited y b) (w 0)) := by
  have a := (@Term.coord (Obj β) 1 0).simple
  exact (Input.simple_const u).visited (simple_fst (simple_fst a)) (simple_snd (simple_fst a))

theorem births : Bounded Mem (coords 1)
    (fun w => OnCell (fun y b r => RowAt u.births (Eval.pair y b) r) (w 0)) := by
  have a := (@Term.coord (Obj β) 1 0).simple
  exact Short.simple_row (Term.param _).simple (Eval.simple_pair
    (simple_fst (simple_fst a)) (simple_snd (simple_fst a))) (simple_snd a)

theorem candidates : Bounded Mem (coords 1) (fun w => OnCell u.Candidate (w 0)) := by
  have a := (@Term.coord (Obj β) 1 0).simple
  exact (Input.simple_const u).candidate
    (simple_fst (simple_fst a)) (simple_snd (simple_fst a)) (simple_snd a)

theorem chosen : Bounded Mem (coords 1) (fun w => OnCell (t.Chosen u j) (w 0)) := by
  have a := (@Term.coord (Obj β) 1 0).simple
  exact t.bounded_chosen (Input.simple_const u) (Term.param _).simple
    (simple_fst (simple_fst a)) (simple_snd (simple_fst a)) (simple_snd a)

theorem assigned : Bounded Mem (coords 1) (fun w => OnCell (t.Assigned u j) (w 0)) := by
  have a := (@Term.coord (Obj β) 1 0).simple
  exact t.bounded_assigned (Input.simple_const u) (Term.param _).simple
    (simple_fst (simple_fst a)) (simple_snd (simple_fst a)) (simple_snd a)

theorem closed : Bounded Mem (coords 1) (fun w => OnCell (fun y _ _ => t.Closed u j y) (w 0)) := by
  have a := (@Term.coord (Obj β) 1 0).simple
  exact t.bounded_closed (Input.simple_const u) (Term.param _).simple (simple_fst (simple_fst a))

theorem small (cs : Cut (projectum β) s) : Mem (profile t s u j).pack (pool h l) := by
  have col : Mem (t.col u u.time) (pool h l) := in_pool h l (lookup_cut h l _)
  have v := cube_small h l cs (P := fun y b _ => u.Visited y b) (visits u)
  have r := cube_small h l cs (P := fun y b r => RowAt u.births (Eval.pair y b) r) (births u)
  have c := cube_small h l cs (P := u.Candidate) (candidates u)
  have q := cube_small h l cs (P := t.Chosen u j) (chosen t u j)
  have a := cube_small h l cs (P := t.Assigned u j) (assigned t u j)
  have z := cube_small h l cs (P := fun y _ _ => t.Closed u j y) (closed t u j)
  exact pool_pair h l
    (pool_pair h l (pool_pair h l (keep_small h l _) (keep_small h l _))
      (pool_pair h l (keep_small h l _) (keep_small h l _)))
    (pool_pair h l
      (pool_pair h l (pool_pair h l (keep_small h l _) col) (pool_pair h l v r))
      (pool_pair h l (pool_pair h l c q) (pool_pair h l a z)))

theorem visited_iff : (profile t s u j).Visited y b ↔ Mem y s ∧ Mem b s ∧ u.Visited y b := by
  rw [Snapshot.Visited, profile]
  simpa only [and_self_left] using cube_iff h s (x := y) (y := b) (z := b)
    (P := fun y b _ => u.Visited y b) (visits u)

theorem birth_iff : (profile t s u j).Birth y b r ↔ Mem y s ∧ Mem b s ∧ Mem r s ∧
    RowAt u.births (Eval.pair y b) r :=
  cube_iff h s (P := fun y b r => RowAt u.births (Eval.pair y b) r) (births u)

theorem candidate_iff : (profile t s u j).Candidate y b q ↔
    Mem y s ∧ Mem b s ∧ Mem q s ∧ u.Candidate y b q :=
  cube_iff h s (P := u.Candidate) (candidates u)

theorem chosen_iff : (profile t s u j).Chosen y b q ↔
    Mem y s ∧ Mem b s ∧ Mem q s ∧ t.Chosen u j y b q :=
  cube_iff h s (P := t.Chosen u j) (chosen t u j)

theorem assigned_iff : (profile t s u j).Assigned y b q ↔
    Mem y s ∧ Mem b s ∧ Mem q s ∧ t.Assigned u j y b q :=
  cube_iff h s (P := t.Assigned u j) (assigned t u j)

theorem closed_iff : (profile t s u j).Closed y ↔ Mem y s ∧ t.Closed u j y := by
  rw [Snapshot.Closed, profile]
  simpa only [and_self_left] using cube_iff h s (x := y) (y := y) (z := y)
    (P := fun y _ _ => t.Closed u j y) (closed t u j)

end Profile
end
end OrdinalRecursion.Long
