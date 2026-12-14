module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.DecisionLaws
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.Spec

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d} {A : Bool → Obj β → Prop}
  {x y q : Block β} {a b : Set.Iio ρ} {n m r s : StrictCofinalityIndex β}
  {c : Offer β ρ} {e : Event β ρ}

theorem disjoint_slots {x : Obj β} (u : Primary h l x) (v : Reserve h l x) : False :=
  zero_ne_one h (u.2.symm.trans v.2)

theorem Slots.next_eq {i : Bool} (p : Slots h l i n m) : next h n = m :=
  (slots_iff h l).mp p |>.2.2

theorem Slots.start_eq {i j : Bool} (p : Slots h l i n m) (q : Slots h l j r m) : n = r :=
  Subtype.ext (succ_injective (congrArg Subtype.val (p.next_eq.trans q.next_eq.symm)))

theorem Slots.lt {i : Bool} (p : Slots h l i n m) : n < m :=
  (next_gt h n).trans_eq p.next_eq

namespace Run

theorem Candidate.slot (p : R.Candidate c) :
    Slots h l (t.source c.block c.label) c.start c.stop := p.1.2.2.2.2.2.1

theorem Candidate.visit (p : R.Candidate c) : R.Visit c.block c.label c.start := p.1.2.1

theorem Candidate.valid (p : R.Candidate c) : t.Valid c.block c.label := p.1.1

theorem Candidate.birth (p : R.Candidate c) : R.Birth c.block c.label c.start c.birth :=
  p.1.2.2.1

theorem Candidate.unfinished (p : R.Candidate c) :
    ∀ m, m < c.start → ¬R.Finish c.block c.label c.birth m := p.1.2.2.2.2.1

theorem Candidate.read (p : R.Candidate c) :
    d.ReadSupport l (d.table c.start) (blockObj h c.q) c.pos := by
  obtain ⟨w, a, _⟩ := p.1.2.2.2.2.2.2.2
  exact d.triple_support l (b := c.neg) (c := w) ((d.read_iff l _ _ _).mpr a)

theorem Candidate.record (p : R.Candidate c) (u : R.Dynamics) :
    (R.step c.start).Candidate (blockObj h c.block) (t.labelObj c.label) (blockObj h c.q) :=
  (u.candidate _ _ _ _).mpr ⟨c.birth, c.stop, c.pos, c.neg, p⟩

theorem Candidate.start_src (p : R.Candidate c) (u : R.Metadata) :
    (R.step c.start).src = boolObj h (t.source c.block c.label) :=
  (u.src _).trans (p.slot.stages h l).2.1

theorem Candidate.start_dst (p : R.Candidate c) (u : R.Metadata) :
    (R.step c.start).dst = boolObj h (!t.source c.block c.label) :=
  (u.dst _).trans (target_eq h l (p.slot.stages h l).2.1)

theorem Candidate.stop_src (p : R.Candidate c) (u : R.Metadata) :
    (R.step c.stop).src = boolObj h (t.source c.block c.label) :=
  (u.src _).trans (p.slot.stages h l).2.2.2.1

theorem Candidate.stop_dst (p : R.Candidate c) (u : R.Metadata) :
    (R.step c.stop).dst = boolObj h (!t.source c.block c.label) :=
  (u.dst _).trans (target_eq h l (p.slot.stages h l).2.2.2.1)

theorem Candidate.later (p : R.Candidate c) (le : c.start ≤ m) :
    d.ReadSupport l (d.table m) (blockObj h c.q) c.pos := by
  obtain ⟨y, a, r⟩ := p.read
  exact ⟨y, d.read_mono l le a, r⟩

theorem Candidate.present (p : R.Candidate c) (u : R.Metadata) (le : c.start ≤ m) :
    Mem (blockObj h c.q) (R.step m).bound := by
  obtain ⟨_, a, _⟩ := p.later le
  exact u.shown _ _ (d.read_at l a).1

theorem Candidate.label_mem (p : R.Candidate c) (u : R.Metadata) (le : c.start ≤ m) :
    Mem (t.labelObj c.label) (R.step m).bound :=
  u.shown _ _ (toZFSet_mem_toZFSet_iff.mpr
    (p.1.2.2.2.2.2.2.1.1.trans_le (d.bounds.mono c.start.property m.property le)))

theorem Metadata.block_mem (u : R.Metadata) (p : t.BlockOK y) (n : StrictCofinalityIndex β) :
    Mem (blockObj h y) (R.step n).bound := by
  rcases t.full with a | e
  · apply u.shown
    exact toZFSet_mem_toZFSet_iff.mpr (y.property.trans_eq (d.bounds.full a _ n.property).symm)
  · have z : y.val = 0 := (p.resolve_right
      (fun g => (g.trans y.property).ne e)).2
    exact u.clock _ _ ((cut_point h _).mpr (z.trans_lt (kappa_limit h).pos))

theorem Earliest.unique (p : R.Earliest y b n r) (u : R.Earliest y b n s) : r = s :=
  le_antisymm (le_of_not_gt fun lt => p.2.2.2 s lt u.2.1 u.2.2.1)
    (le_of_not_gt fun lt => u.2.2.2 r lt p.2.1 p.2.2.1)

theorem Dynamics.birth_unique (u : R.Dynamics) (v : R.Visit y b n)
    (p : R.Birth y b n r) (q : R.Birth y b n s) : r = s := by
  rcases (u.birth _ _ _ _ v).mp p with ⟨m, rfl⟩ | ⟨m, p⟩ <;>
    rcases (u.birth _ _ _ _ v).mp q with ⟨j, rfl⟩ | ⟨j, q⟩
  · rfl
  · exact (j m).elim
  · exact (m j).elim
  · exact p.unique q

theorem Candidate.reserve (p : R.Candidate c) (u : R.Dynamics) :
    R.Birth c.block c.label c.stop c.birth :=
  (u.reserve _ _ _ _ _ p.visit p.slot).mpr p.birth

theorem Candidate.reserve_unique (p : R.Candidate c) (u : R.Dynamics)
    (e : R.Birth c.block c.label c.stop r) : r = c.birth :=
  u.birth_unique p.visit ((u.reserve _ _ _ _ _ p.visit p.slot).mp e) p.birth

theorem Candidate.lookup (p : R.Candidate c) (u : R.Dynamics) :
    t.birth (R.step c.stop) (blockObj h c.block) (t.labelObj c.label) = obj h c.birth := by
  unfold Labels.birth
  refine lookup_eq h (in_dom h l c.birth) (p.reserve u) ?_
  intro z hz a
  obtain ⟨r, rfl⟩ := of_cut h hz
  exact (obj_eq h _ _).mpr (p.reserve_unique u a)

theorem Candidate.unique (u : R.Dynamics) {U V W X : Obj β}
    (p : R.Candidate ⟨y, b, r, n, m, q, U, V⟩) (e : R.Candidate ⟨y, b, s, n, m, q, W, X⟩) :
    r = s ∧ U = W ∧ V = X := by
  obtain ⟨w, f, _⟩ := p.1.2.2.2.2.2.2.2
  obtain ⟨x, g, _⟩ := e.1.2.2.2.2.2.2.2
  obtain ⟨a, v, _⟩ := Eval.triple_eq.mp
    (d.listing.single _ _ _ (d.show_sound _ _ _ f) (d.show_sound _ _ _ g))
  exact ⟨u.birth_unique p.visit p.birth e.birth, a, v⟩

theorem Chosen.eligible (v : R.Chosen y b m q) (u : R.Metadata) (k : R.Dynamics) :
    ∃ r n U V, R.Eligible ⟨y, b, r, n, m, q, U, V⟩ :=
  ((k.eligible _ _ _ _).mp (t.chosen_eligible (u.bound _) v)).2

theorem Commit.eligible (v : R.Commit c) (u : R.Metadata) (k : R.Dynamics) : R.Eligible c := by
  rcases c with ⟨y, b, r, n, m, q, U, V⟩
  obtain ⟨s, w, X, Y, a⟩ := v.2.eligible u k
  obtain rfl : n = w := v.1.slot.start_eq a.1.slot
  obtain ⟨rfl, rfl, rfl⟩ := Candidate.unique k v.1 a.1
  exact a

theorem Commit.finish (v : R.Commit c) (k : R.Dynamics) :
    R.Finish c.block c.label c.birth c.stop := ⟨c.q, v.2, v.1.reserve k⟩

theorem Finish.commit (f : R.Finish y b r m) (u : R.Metadata) (k : R.Dynamics) :
    ∃ n q U V, R.Commit ⟨y, b, r, n, m, q, U, V⟩ := by
  obtain ⟨q, v, z⟩ := f
  obtain ⟨s, n, U, V, a⟩ := v.eligible u k
  obtain rfl : r = s := a.1.reserve_unique k z
  exact ⟨n, q, U, V, a.1, v⟩

theorem bit_iff (u : R.Metadata) (k : R.Dynamics) : R.Bit y b m ↔ ∃ q, R.Chosen y b m q := by
  constructor
  · rintro ⟨_, q, v, _⟩
    exact ⟨q, v⟩
  · rintro ⟨q, v⟩
    obtain ⟨r, _, _, _, a⟩ := v.eligible u k
    exact ⟨r, q, v, a.1.reserve k⟩

theorem Bit.reserve (f : R.Bit y b m) (u : R.Metadata) (k : R.Dynamics) :
    Reserve h l (obj h m) := by
  obtain ⟨_, _, _, _, v⟩ := ((bit_iff u k).mp f).choose_spec.eligible u k
  exact (v.1.slot.stages h l).2.2.1

end Run
end
end OrdinalRecursion.Long
