module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.ClearTest
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.FinalRead

namespace OrdinalRecursion.Long.Labels

@[expose] public section

open Order Ordinal ZFSet Schedule High

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β} (t : Labels h l ρ)
    {d : Displays h} {R : Run t d} {c : Offer β ρ}

noncomputable def reviewKey (c : Offer β ρ) (e : Event β ρ) :=
  bigKey (blockObj h c.q) (boolObj h e.side) (Eval.tag h e.kind.val) (blockObj h e.block)
    (t.labelObj e.label) (obj h e.time) (obj h e.birth) (obj h e.index)

theorem reviewed_iff (v : t.Valid c.block c.label) (e : Event β ρ) :
    t.Reviewed (blockObj h c.block) (t.labelObj c.label) (obj h c.stop) (boolObj h e.side)
      (Eval.tag h e.kind.val) (blockObj h e.block) (t.labelObj e.label)
      (obj h e.time) (obj h e.birth) (obj h e.index) ↔
    Run.Reviews (t := t) c (t.event e) ∧ t.PredictsEvent c.block c.label e := by
  simp only [Reviewed, t.innerReport_eq v, t.outerReport_eq v, blockObj_mem, blockObj_eq,
    t.labelObj_mem, obj_mem, obj_eq, Run.Reviews, event, PredictsEvent,
    le_iff_lt_or_eq, outerCode, innerCode]

theorem excludes_iff (v : t.Valid c.block c.label) (w : Obj β) :
    t.Excludes (blockObj h c.block) (t.labelObj c.label) (blockObj h c.q)
      (obj h c.stop) (boolObj h (!t.source c.block c.label)) w ↔
    ∃ e : Event β ρ, e.side = (!t.source c.block c.label) ∧ w = t.reviewKey c e ∧
      Run.Reviews (t := t) c (t.event e) ∧ t.PredictsEvent c.block c.label e := by
  constructor
  · rintro ⟨key, ⟨hk, hx, ha, hn, hr, hj⟩, g⟩
    obtain ⟨k, ek⟩ := t.tag_iff.mp hk
    obtain ⟨x, ex⟩ := of_block_cut h hx
    obtain ⟨a, ea⟩ := t.of_label_cut ha
    obtain ⟨n, en⟩ := of_cut h hn
    obtain ⟨r, er⟩ := of_cut h hr
    obtain ⟨j, ej⟩ := of_cut h hj
    rw [ek, ex, ea, en, er, ej] at key g
    exact ⟨⟨k, x, a, n, r, j, !t.source c.block c.label⟩, rfl, key, (t.reviewed_iff v _).mp g⟩
  · rintro ⟨e, s, rfl, g⟩
    rw [← s]
    simp only [Excludes, reviewKey, field, lastIndex, bigKey, Eval.triple,
      fst_pair, snd_pair, true_and]
    exact ⟨⟨t.tag_iff.mpr ⟨_, rfl⟩, blockObj_cut h _, t.labelObj_cut _, obj_cut h _, obj_cut h _,
      obj_cut h _⟩, (t.reviewed_iff v e).mpr g⟩

theorem review_bounds (a : R.Metadata) (p : R.Candidate c) {e : Event β ρ}
    (v : Run.Reviews (t := t) c (t.event e)) :
    Mem (blockObj h e.block) (R.step c.stop).bound ∧
      Mem (t.labelObj e.label) (R.step c.stop).bound := by
  have b := t.block_ok p.valid
  have m := a.block_mem b c.stop
  have tr := (isOrdinal_toZFSet (projectum β)).mem (a.bound c.stop)
  rcases v with ⟨lt, _⟩ | ⟨_, eq, lt, _⟩
  · have s : e.block < c.block := lt
    refine ⟨tr.isTransitive.mem_trans ((blockObj_mem h _ _).mpr s) m, ?_⟩
    rcases t.full with val | eq
    · apply a.shown
      exact toZFSet_mem_toZFSet_iff.mpr
        ((e.label.property.trans_le t.le).trans_eq (d.bounds.full val _ c.stop.property).symm)
    · have z := (b.resolve_right (fun g => (g.trans c.block.property).ne eq)).2
      exact (not_lt_of_ge (z.le.trans (zero_le (a := e.block.val))) s).elim
  · have z : e.block = c.block := eq
    rw [z]
    exact ⟨m, tr.isTransitive.mem_trans ((t.labelObj_mem e.label _).mpr lt)
      (p.label_mem a p.slot.lt.le)⟩

theorem review_large (a : R.Metadata) (live : Single.Live h (projectum β) R.live)
    (scale : RegularScale β R.scale) (p : R.Candidate c) {e : Event β ρ}
    (v : Run.Reviews (t := t) c (t.event e)) :
    Mem (t.reviewKey c e) (R.step c.stop).big ↔
      R.Large e.side e.index c.pos (t.event e).region := by
  obtain ⟨mx, mb⟩ := t.review_bounds a p v
  have w := omega0_le_of_isSuccLimit (kappa_limit h)
  have f := a.clock c.stop
  have g := t.big_iff d (a.big c.stop) (p.later p.slot.lt.le) (p.present a p.slot.lt.le)
    (f _ (bit_cut h w e.side)) (f _ (tag_cut h w e.kind.val)) mx mb (f _ (obj_cut h e.time))
    (f _ (obj_cut h e.birth)) (f _ (obj_cut h e.index))
  exact g.trans (Run.large_iff (R := R) (i := e.side) (n := e.index)
    (U := c.pos) (W := t.eventArea e) live scale).symm

theorem clear_iff (a : R.Metadata) (live : Single.Live h (projectum β) R.live)
    (scale : RegularScale β R.scale) (p : R.Candidate c) :
    t.Clear (R.step c.stop) (blockObj h c.block) (t.labelObj c.label) (blockObj h c.q) ↔
    ∀ e, Run.Reviews (t := t) c e → e.side = (!t.source c.block c.label) →
      t.Report c.block c.label e → ¬R.Large e.side e.index c.pos e.region := by
  unfold Clear
  rw [a.time, p.stop_dst a]
  constructor
  · rintro r _ v s ⟨e, rfl, g⟩ large
    exact r _ ((t.review_large a live scale p v).mpr large)
      ((t.excludes_iff p.valid _).mpr ⟨e, s, rfl, v, g⟩)
  · intro r w m x
    obtain ⟨e, s, rfl, v, g⟩ := (t.excludes_iff p.valid w).mp x
    exact r _ v s ⟨e, rfl, g⟩ ((t.review_large a live scale p v).mp m)

end
end OrdinalRecursion.Long.Labels
