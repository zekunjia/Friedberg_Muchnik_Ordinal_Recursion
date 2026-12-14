module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Clear
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.InitialInput
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.Metadata

namespace OrdinalRecursion.Long.Run

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d}
  {G S : StrictCofinalityIndex β → Obj β} {c : Offer β ρ} {n m : StrictCofinalityIndex β} {i : Bool}

structure Screening (R : Run t d) (G S : StrictCofinalityIndex β → Obj β) : Prop where
  layout : R.Layout G
  keep : ∀ n y b q, (R.step n).Eligible y b q ↔
    Mem y (R.step n).bound ∧ Mem b (R.step n).bound ∧ Mem q (R.step n).bound ∧
      t.Keep (R.step n) (G n) (S n) y b q
  pass : ∀ n i q U V w, (R.step n).dst = boolObj h i → Mem q (R.step n).bound →
    d.ReadTriple l (d.table n) q U V w → (Mem q (S n) ↔ R.ledger.Pass Mem i n U V)
  candidate : ∀ n y b q, (R.step n).Candidate (blockObj h y) (t.labelObj b) (blockObj h q) ↔
    ∃ r m U V, R.Candidate ⟨y, b, r, n, m, q, U, V⟩
  bounds : ∀ n y b q, (R.step n).Candidate y b q →
    Mem y (R.step n).bound ∧ Mem b (R.step n).bound ∧ Mem q (R.step n).bound

namespace Screening

theorem eligible_label (s : R.Screening G S) (m : StrictCofinalityIndex β) (y b q : Obj β)
    (p : (R.step m).Eligible y b q) : Cut ρ b :=
  ((s.keep _ _ _ _).mp p).2.2.2.2.2.1

theorem previous (s : R.Screening G S) (p : Slots h l i n m) :
    prior h l (G m) (R.step m).prev = profile t (d.span l m) (R.step n) (obj h (R.index n)) := by
  rw [s.layout.prev, prev_eq h p.next_eq, s.layout.history _ _ p.lt]

theorem primary_of_reserve (s : R.Screening G S) (p : Reserve h l (R.step m).time) :
    ∃ i n, Slots h l i n m := by
  rw [s.layout.time] at p
  have a : ∃ i, source h l (obj h m) = boolObj h i := by
    rw [source_eq h l p.1]
    exact p.1.2.elim (fun e => ⟨false, e⟩) (fun e => ⟨true, e⟩)
  obtain ⟨i, e⟩ := a
  exact ⟨i, (reserve_iff h l).mpr ⟨p, e⟩⟩

theorem pass_iff (s : R.Screening G S) (a : R.Metadata) (p : R.Candidate c) :
    Mem (blockObj h c.q) (S c.stop) ↔
      R.ledger.Pass Mem (!t.source c.block c.label) c.stop c.pos c.neg := by
  obtain ⟨w, v, _⟩ := p.1.2.2.2.2.2.2.2
  exact s.pass _ _ _ _ _ w (p.stop_dst a) (p.present a p.slot.lt.le)
    (d.read_mono l p.slot.lt.le ((d.read_iff l _ _ _).mpr v))

theorem present (s : R.Screening G S) (p : R.Candidate c) :
    (R.step c.start).Candidate (blockObj h c.block) (t.labelObj c.label) (blockObj h c.q) :=
  (s.candidate _ _ _ _).mpr ⟨c.birth, c.stop, c.pos, c.neg, p⟩

theorem candidate_test (s : R.Screening G S) (a : R.Metadata)
    (live : Single.Live h (projectum β) R.live) (scale : RegularScale β R.scale)
    (p : R.Candidate c) :
    (R.step c.stop).Eligible (blockObj h c.block) (t.labelObj c.label) (blockObj h c.q) ↔
      Mem (blockObj h c.block) (R.step c.stop).opens ∧ R.Eligible c := by
  obtain ⟨hy, hb, hq⟩ := s.bounds _ _ _ _ (s.present p)
  have lt := p.slot.lt.le
  have my := s.layout.into_span lt hy
  have mb := s.layout.into_span lt hb
  have mq := s.layout.into_span lt hq
  rw [s.keep, and_iff_right (s.layout.into_bound lt hy), and_iff_right (s.layout.into_bound lt hb),
    and_iff_right (s.layout.into_bound lt hq), Labels.Keep, s.previous p.slot,
    Profile.candidate_iff, Profile.assigned_iff, s.pass_iff a p, t.clear_iff a live scale p]
  have r : Reserve h l (R.step c.stop).time := by
    rw [a.time]
    exact (p.slot.stages h l).2.2.1
  simp only [and_iff_right r, and_iff_right (t.labelObj_cut _), and_iff_right my,
    and_iff_right mb, and_iff_right mq, and_iff_right (s.present p),
    Eligible, and_iff_right p, Assigned]

theorem from_reserve (s : R.Screening G S) {y : Block β} {b : Set.Iio ρ} {q : Block β}
    (v : (R.step m).Eligible (blockObj h y) (t.labelObj b) (blockObj h q)) :
    ∃ r n U V, R.Candidate ⟨y, b, r, n, m, q, U, V⟩ := by
  obtain ⟨_, _, _, rs, _, _, g, _⟩ := (s.keep _ _ _ _).mp v
  obtain ⟨i, n, slot⟩ := s.primary_of_reserve rs
  rw [s.previous slot, Profile.candidate_iff] at g
  obtain ⟨r, w, U, V, p⟩ := (s.candidate n y b q).mp g.2.2.2
  have eq : w = m := p.slot.next_eq.symm.trans slot.next_eq
  subst w
  exact ⟨r, n, U, V, p⟩

theorem eligible (s : R.Screening G S) (a : R.Metadata)
    (live : Single.Live h (projectum β) R.live) (scale : RegularScale β R.scale)
    (m : StrictCofinalityIndex β) (y : Block β) (b : Set.Iio ρ) (q : Block β) :
    (R.step m).Eligible (blockObj h y) (t.labelObj b) (blockObj h q) ↔
      Mem (blockObj h y) (R.step m).opens ∧ ∃ r n U V, R.Eligible ⟨y, b, r, n, m, q, U, V⟩ := by
  constructor
  · intro v
    obtain ⟨r, n, U, V, p⟩ := s.from_reserve v
    obtain ⟨o, z⟩ := (s.candidate_test a live scale p).mp v
    exact ⟨o, r, n, U, V, z⟩
  · rintro ⟨o, r, n, U, V, p⟩
    exact (s.candidate_test a live scale p.1).mpr ⟨o, p⟩

end Screening
end
end OrdinalRecursion.Long.Run
