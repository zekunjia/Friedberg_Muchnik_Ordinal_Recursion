module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.FinalGuard

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d} {A : Bool → Obj β → Prop}
  {x y q : Block β} {a b : Set.Iio ρ} {n m r s : StrictCofinalityIndex β}
  {c : Offer β ρ} {e : Event β ρ}

namespace Run

theorem Candidate.next_block (p : R.Candidate c) (r : ρ < theta β)
    (v : c.block < y) : t.BlockOK y :=
  .inr (((t.block_ok p.valid).resolve_left (fun d => r.ne d.1)).trans v)

theorem Sent.destination (p : R.Sent c y) : c.block < y ∧ c.q < y :=
  ⟨(blockObj_mem h _ _).mp p.2.2.2.1.2.2.1, (blockObj_mem h _ _).mp p.2.2.2.1.2.2.2.1⟩

theorem Sent.ok (p : R.Sent c y) : t.BlockOK y :=
  p.1.next_block p.2.2.2.1.1 p.destination.1

theorem Sent.shut (p : R.Sent c y) (u : R.Metadata) : R.Shut y :=
  ⟨c.start, .inl ⟨_, u.block_mem (t.block_ok p.1.valid) _, _, p.1.label_mem u le_rfl,
    _, p.1.present u le_rfl, p.2⟩⟩

theorem remains_open (u : R.Metadata) (v : t.Valid y b) (p : ¬R.Shut y)
    (n : StrictCofinalityIndex β) :
    R.OpenAt y n := by
  have z := (u.opens n y).mpr ⟨u.block_mem (t.block_ok v) _, fun s _ m => p ⟨s, m⟩⟩
  exact ⟨t.block_ok v, z, fun _ e => p ⟨n, .inr ⟨z, e⟩⟩⟩

section Closing

variable (u : R.Metadata) (k : R.Dynamics)
include u k

theorem receives (p : t.Receives (R.step n) (obj h (R.index n)) (blockObj h y)) :
    ∃ c, R.Sent c y ∧ c.start = n := by
  obtain ⟨x, v, b, _, q, w, g⟩ := p
  obtain ⟨x, rfl⟩ := of_block_cut h (u.below _ _ v)
  obtain ⟨q, rfl⟩ := of_block_cut h (u.below _ _ w)
  obtain ⟨b, rfl⟩ := t.of_label_cut (k.candidate_label _ _ _ _ g.1)
  obtain ⟨r, m, U, V, z⟩ := (k.candidate _ _ _ _).mp g.1
  exact ⟨⟨x, b, r, n, m, q, U, V⟩, ⟨z, g⟩, rfl⟩

theorem blocked (p : t.Blocked (R.step n) (blockObj h y)
    (t.outerTable (R.step n) (obj h (R.index n)))) :
    ρ < theta β ∧ ∃ c, R.Commit c ∧ c.stop = n ∧ c.block < y ∧
      t.BlockLarge (R.step n) (R.step n).level (blockObj h c.q) (blockObj h y) := by
  obtain ⟨r, x, g, b, q, z, w⟩ := (t.blocked_iff (u.bound _)).mp p
  obtain ⟨x, rfl⟩ := of_block_cut h (u.below _ _ z.1)
  obtain ⟨b, rfl⟩ := t.of_label_cut (k.eligible_label _ _ _ _ (t.chosen_eligible (u.bound _) z))
  obtain ⟨q, rfl⟩ := of_block_cut h (u.below _ _ ((t.chosen_iff (u.bound _)).mp z).2.2.2.2.1)
  have z' : R.Chosen x b n q := z
  obtain ⟨a, m, U, V, v⟩ := z'.eligible u k
  exact ⟨r, ⟨x, b, a, m, n, q, U, V⟩, ⟨v.1, z'⟩, rfl, (blockObj_mem h _ _).mp g, w⟩

theorem primary_unblocked (p : Primary h l (obj h n)) :
    ¬t.Blocked (R.step n) (blockObj h y) (t.outerTable (R.step n) (obj h (R.index n))) := by
  intro g
  obtain ⟨_, _, v, rfl, _⟩ := blocked u k g
  exact disjoint_slots p (v.1.slot.stages h l).2.2.1

theorem reserve_no_send (p : Reserve h l (obj h n)) :
    ¬t.Receives (R.step n) (obj h (R.index n)) (blockObj h y) := by
  intro g
  obtain ⟨_, v, rfl⟩ := receives u k g
  exact disjoint_slots (v.1.slot.stages h l).1 p

theorem closing (a : R.Payments A) (p : R.Shut y) : (∃ c, R.Sent c y) ∨
    ∃ c, R.Commit c ∧ c.block < y ∧ R.OpenAt y c.start ∧
      R.Large (!t.source c.block c.label) (R.index c.start) c.pos (R.data.blockSet y) := by
  obtain ⟨n, g|⟨z, g⟩⟩ := p
  · obtain ⟨c, v, _⟩ := receives u k g
    exact .inl ⟨c, v⟩
  obtain ⟨r, c, v, rfl, lt, w⟩ := blocked u k g
  have o := v.1.next_block r lt
  refine .inr ⟨c, v, lt, ⟨o, ?_, fun _ => primary_unblocked u k (v.1.slot.stages h l).1⟩,
    (v.block_large u a o).mp w⟩
  exact (u.opens _ _).mpr ⟨u.block_mem o _, fun m e =>
    ((u.opens _ _).mp z).2 m (e.trans v.1.slot.lt)⟩

end Closing

theorem Commit.closes (v : R.Commit c) (u : R.Metadata) (a : R.Payments A)
    (lt : c.block < y) (g : R.Large (!t.source c.block c.label)
      (R.index c.start) c.pos (R.data.blockSet y)) : R.Stopped y c.stop := by
  refine or_iff_not_imp_left.mpr fun z => ?_
  have ok := not_not.mp z
  refine or_iff_not_imp_left.mpr fun d => ?_
  have s : ρ < theta β := by
    rcases ok with ⟨_, e⟩ | r
    · exact (not_lt_of_ge (e.le.trans (zero_le (a := c.block.val))) lt).elim
    · exact r.trans y.property
  exact ⟨(v.1.slot.stages h l).2.2.1, .inr ⟨(u.opens _ _).mpr
    ⟨u.block_mem ok _, fun n e p => d ⟨n, e, p⟩⟩, (t.blocked_iff (u.bound _)).mpr
      ⟨s, _, (blockObj_mem h _ _).mpr lt, _, _, v.2, (v.block_large u a ok).mpr g⟩⟩⟩

end Run
end
end OrdinalRecursion.Long
