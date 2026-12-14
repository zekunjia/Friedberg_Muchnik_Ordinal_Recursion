module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.FinalChoice
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.FinalClosures

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d} {A : Bool → Obj β → Prop}
  {x y q : Block β} {a b : Set.Iio ρ} {n m r s : StrictCofinalityIndex β}
  {c : Offer β ρ} {e : Event β ρ}

namespace Run

def Description (R : Run t d) (e : Event β ρ) : Prop :=
  (∃ c, R.Sent c e.block ∧ e.time = c.start ∧
    t.eventArea e = block h l (blockObj h e.block)) ∨
  (¬t.AboveKappa ∧ (∃ r m q U V, R.Candidate ⟨e.block, e.label, r, e.time, m, q, U, V⟩) ∧
    t.eventArea e = tail h l (blockObj h e.block) (obj h e.time)) ∨
  (∃ r n q U V, R.Commit ⟨e.block, e.label, r, n, e.time, q, U, V⟩ ∧
    e.side = t.source e.block e.label ∧
    t.eventArea e = row h l (blockObj h e.block) (t.labelObj e.label) (obj h r)) ∨
  ((∃ r n q U V, R.ToHit ⟨e.block, e.label, r, n, e.time, q, U, V⟩) ∧
    e.side = (!t.source e.block e.label) ∧
    t.eventArea e = t.hit (blockObj h e.block) (t.labelObj e.label)
      (obj h e.time) (boolObj h e.side))

theorem Actual.size (v : R.Actual e) : e.index = R.index e.time := by
  obtain ⟨_, _, _, g, _⟩ := v
  exact g

theorem Actual.description (v : R.Actual e) (u : R.Metadata) (k : R.Dynamics) :
    R.Description e := by
  obtain ⟨y, q, ⟨_, _, _, _, z⟩, _, si, br⟩ := v
  rcases z with ⟨tag, w⟩ | ⟨eq, z⟩
  · obtain ⟨r, m, U, V, g⟩ := (k.candidate _ _ _ _).mp w.1
    exact .inl ⟨⟨y, e.label, r, e.time, m, q, U, V⟩, ⟨g, w⟩, rfl,
      by rw [Labels.eventArea, tag, t.region_zero]⟩
  obtain rfl := (blockObj_eq h _ _).mp eq
  right
  rcases z with ⟨tag, j, w⟩ | ⟨tag, w⟩ | ⟨tag, j, w, _⟩ | ⟨tag, _, w⟩
  · have p : R.Chosen e.block e.label e.time q := w
    obtain ⟨r, n, U, V, g⟩ := p.eligible u k
    simp [Labels.eventSide, Labels.Finishes, branch, tag] at si
    have a : r = start h := g.1.marked k j
    exact .inr (.inl ⟨r, n, q, U, V, ⟨g.1, w⟩, (Short.bit_eq h _ _).mp (si.trans (g.1.stop_src u)),
      by rw [Labels.eventArea, tag, t.region_one, a]; rfl⟩)
  · obtain ⟨r, n, U, V, g⟩ := ((k.eligible _ _ _ _).mp w.2.2.2.2.2.2.1).2
    simp [Labels.eventSide, Labels.Finishes, branch, tag, Eval.tag_eq] at si
    exact .inr (.inr ⟨⟨r, n, q, U, V, g.1, w⟩, (Short.bit_eq h _ _).mp (si.trans (g.1.stop_dst u)),
      by rw [Labels.eventArea, tag, t.region_two]⟩)
  · obtain ⟨r, m, U, V, g⟩ := (k.candidate _ _ _ _).mp w
    exact .inl ⟨j, ⟨r, m, q, U, V, g⟩, by rw [Labels.eventArea, tag, t.region_three]⟩
  · have p : R.Chosen e.block e.label e.time q := w
    obtain ⟨r, n, U, V, g⟩ := p.eligible u k
    simp [Labels.eventSide, Labels.Finishes, Labels.eventBirth, branch, tag] at si br
    have a : obj h e.birth = obj h r := br.trans (g.1.lookup k)
    exact .inr (.inl ⟨r, n, q, U, V, ⟨g.1, w⟩, (Short.bit_eq h _ _).mp (si.trans (g.1.stop_src u)),
      by rw [Labels.eventArea, tag, t.region_four, a]⟩)

theorem Description.in_block (v : R.Description e) {w : Obj β} (g : Mem w (t.eventArea e)) :
    R.data.blockSet e.block w := by
  rcases v with ⟨_, _, _, eq⟩ | ⟨j, _, eq⟩ | ⟨r, _, _, _, _, _, _, eq⟩ |
    ⟨⟨_, _, _, _, _, p⟩, _, eq⟩ <;>
    rw [eq] at g
  · exact g
  · obtain ⟨_, _, _, m⟩ := (R.tail_iff j).mp g
    exact row_in_block m
  · exact row_in_block (R := R) (b := e.label) (r := r) g
  · obtain ⟨_, _, _, _, _, _, m⟩ := (R.hit_iff p.1.valid).mp g
    exact row_in_block m

theorem Description.marked (v : R.Description e) (u : R.Metadata) (k : R.Dynamics)
    (j : t.AboveKappa) (s : ¬R.Shut e.block) : R.data.MarkedEvent (t.event e) := by
  rcases v with ⟨_, p, _⟩ | ⟨z, _⟩ | ⟨r, _, _, _, _, p, i, eq⟩ | ⟨⟨_, _, _, _, _, p⟩, i, eq⟩
  · exact (s (p.shut u)).elim
  · exact (z j).elim
  · obtain rfl : r = start h := p.1.marked k j
    refine ⟨p.1.valid, chosen_agrees u k j p.2, .inl ⟨p.finish k, i, ?_⟩⟩
    intro x g
    change Mem x (t.eventArea e) at g
    rw [eq] at g
    exact g
  · refine ⟨p.1.valid, hit_agrees u k p, .inr ⟨hit_zero u k p, i, ?_⟩⟩
    intro x g
    change Mem x (t.eventArea e) at g
    rw [eq] at g
    exact (R.hit_iff p.1.valid).mp g

theorem Description.changing (v : R.Description e) (u : R.Metadata) (k : R.Dynamics)
    (j : ¬t.AboveKappa) (s : ¬R.Shut e.block) : R.data.ChangingEvent (t.event e) := by
  rcases v with ⟨_, p, _⟩ | ⟨_, _, eq⟩ | ⟨r, _, _, _, _, p, i, eq⟩ | ⟨⟨_, _, _, _, _, p⟩, _⟩
  · exact (s (p.shut u)).elim
  · left
    intro x g
    change Mem x (t.eventArea e) at g
    rw [eq] at g
    exact (R.tail_iff j).mp g
  · refine .inr ⟨r, p.finish k, i, ?_⟩
    intro x g
    change Mem x (t.eventArea e) at g
    rw [eq] at g
    exact g
  · exact (j p.2.2.2.2.2.1).elim

theorem Description.opened (v : R.Description e) (u : R.Metadata) (k : R.Dynamics) :
    R.OpenAt e.block e.time := by
  rcases v with ⟨_, p, eq, _⟩ | ⟨_, ⟨_, _, _, _, _, p⟩, _⟩ | ⟨_, _, _, _, _, p, _⟩ |
    ⟨⟨_, _, _, _, _, p⟩, _⟩
  · rw [eq]
    exact ⟨p.ok, p.2.2.2.1.2.1, fun _ => primary_unblocked u k (p.1.slot.stages h l).1⟩
  · exact ⟨t.block_ok p.valid, k.visited _ _ _ p.visit,
      fun _ => primary_unblocked u k (p.slot.stages h l).1⟩
  · exact ⟨t.block_ok p.1.valid, p.2.2.1⟩
  · exact ⟨t.block_ok p.1.valid, p.2.2.2.2.1⟩

theorem Description.not_stopped (v : R.Description e) (u : R.Metadata) (k : R.Dynamics)
    (lt : m < e.time ∨ (t.AboveKappa ∧ m = e.time)) : ¬R.Stopped e.block m := by
  have o := v.opened u k
  have prev := ((u.opens _ _).mp o.2.1).2
  rintro (g | ⟨n, r, z⟩ | ⟨p, z⟩)
  · exact g o.1
  · exact prev n (r.trans_le (lt.elim (·.le) (·.2.le))) z
  · rcases lt with g | ⟨j, rfl⟩
    · exact prev m g z
    · exact o.2.2 j (z.resolve_left (reserve_no_send u k p)).2

theorem Description.common_side (v : R.Description e) (u : R.Metadata)
    (j : ¬t.AboveKappa) (w : R.Commit c) (eq : c.stop = e.time) :
    e.side = t.source c.block c.label := by
  have p : Reserve h l (obj h e.time) := eq ▸ (w.1.slot.stages h l).2.2.1
  rcases v with ⟨_, g, r, _⟩ | ⟨_, ⟨_, _, _, _, _, g⟩, _⟩ | ⟨_, _, _, _, _, g, i, _⟩ |
    ⟨⟨_, _, _, _, _, g⟩, _⟩
  · exact (disjoint_slots (g.1.slot.stages h l).1 (r ▸ p)).elim
  · exact (disjoint_slots (g.slot.stages h l).1 p).elim
  · have s := w.1.stop_src u
    rw [eq] at s
    exact i.trans ((Short.bit_eq h _ _).mp ((g.1.stop_src u).symm.trans s))
  · exact (j g.2.2.2.2.2.1).elim

end Run
end
end OrdinalRecursion.Long
