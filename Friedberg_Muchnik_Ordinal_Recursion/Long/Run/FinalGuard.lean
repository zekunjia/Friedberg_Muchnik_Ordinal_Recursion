module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.ClockMembers
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.FinalRegions

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d} {A : Bool → Obj β → Prop}
  {x y q : Block β} {b : Set.Iio ρ} {n m r s : StrictCofinalityIndex β}
  {c : Offer β ρ} {e : Event β ρ}

namespace Run

theorem Metadata.tick_mem (u : R.Metadata) (n m : StrictCofinalityIndex β) :
    Mem (obj h m) (R.step n).bound := u.clock _ _ (obj_cut h m)

theorem Metadata.zero_mem (u : R.Metadata) (n : StrictCofinalityIndex β) :
    Mem (zeroObj h) (R.step n).bound :=
  u.tick_mem n (start h)

section Guard

variable (u : R.Metadata) (a : R.Payments A)
include u a

theorem Candidate.block_large (p : R.Candidate c) (le : c.start ≤ n)
    (dst : (R.step n).dst = boolObj h (!t.source c.block c.label)) (v : t.BlockOK y) :
    t.BlockLarge (R.step n) (obj h (R.index c.start)) (blockObj h c.q) (blockObj h y) ↔
    R.Large (!t.source c.block c.label) (R.index c.start) c.pos (R.data.blockSet y) := by
  have z := u.zero_mem n
  have m := t.big_iff d (u.big n) (p.later le) (p.present u le)
    (u.bit_mem n (!t.source c.block c.label)) (u.tag_mem n 0) (u.block_mem v n)
    z z z (u.tick_mem n (R.index c.start))
  rw [t.region_zero, ← a.large] at m
  rw [Labels.BlockLarge, dst]
  exact m

theorem Commit.block_large (p : R.Commit c) (v : t.BlockOK y) :
    t.BlockLarge (R.step c.stop) (R.step c.stop).level (blockObj h c.q) (blockObj h y) ↔
    R.Large (!t.source c.block c.label) (R.index c.start) c.pos (R.data.blockSet y) := by
  rw [u.level _ _ _ p.1.slot]
  exact p.1.block_large u a p.1.slot.lt.le (p.1.stop_dst u) v

theorem Candidate.tail_large (p : R.Candidate c) (j : ¬t.AboveKappa)
    (v : R.Large (!t.source c.block c.label) (R.index c.start) c.pos
      (R.data.Tail c.block c.start)) :
    (R.step c.start).Big (blockObj h c.q) (R.step c.start).dst (Eval.tag h 3)
      (blockObj h c.block) (zeroObj h) (R.step c.start).time (zeroObj h)
      (obj h (R.index c.start)) := by
  have z := u.zero_mem c.start
  have m := t.big_iff d (u.big c.start) (p.read) (p.present u le_rfl)
    (u.bit_mem _ (!t.source c.block c.label)) (u.tag_mem _ 3)
    (u.block_mem (t.block_ok p.valid) _) z (u.tick_mem _ c.start) z (u.tick_mem _ (R.index c.start))
  rw [t.region_three, ← a.large] at m
  rw [p.start_dst u, u.time]
  apply m.mpr
  exact a.weaken _ _ _ _ _ _ le_rfl (fun _ => (R.tail_iff j).mpr) v

theorem Commit.hit_small (j : t.AboveKappa) (v : R.Commit c) :
    ¬R.Large (!t.source c.block c.label) (R.index c.stop) c.pos
      (R.data.Hit c.block c.label c.stop (!t.source c.block c.label)) := by
  have le := v.1.slot.lt.le
  have m := t.big_iff d (u.big c.stop) (v.1.later le) (v.1.present u le)
    (u.bit_mem _ (!t.source c.block c.label)) (u.tag_mem _ 2)
    (u.block_mem (t.block_ok v.1.valid) _) (v.1.label_mem u le)
    (u.tick_mem _ c.stop) (u.zero_mem _) (u.tick_mem _ (R.index c.stop))
  rw [t.region_two, ← a.large] at m
  have no := t.chosen_small (u.bound c.stop) j v.2
  rw [v.1.stop_dst u, u.time] at no
  intro g
  exact no (m.mpr (a.weaken _ _ _ _ _ _ le_rfl (fun _ => (R.hit_iff v.1.valid).mpr) g))

end Guard

theorem Candidate.terminal (p : R.Candidate c) (u : R.Metadata) (k : R.Dynamics) (a : R.Payments A)
    (lt : c.block < y) (q : c.q < y) (o : R.OpenAt y c.start)
    (g : R.Large (!t.source c.block c.label) (R.index c.start) c.pos (R.data.blockSet y)) :
    R.Assigned c := by
  have z : ρ < theta β := by
    rcases o.1 with ⟨_, e⟩ | r
    · exact (not_lt_of_ge (e.le.trans (zero_le (a := c.block.val))) lt).elim
    · exact r.trans y.property
  exact t.terminal_rule (u.bound _) (p.record k) (u.block_mem o.1 _)
    ⟨z, o.2.1, (blockObj_mem h _ _).mpr lt, (blockObj_mem h _ _).mpr q,
      (p.block_large u a le_rfl (p.start_dst u) o.1).mpr g⟩

theorem Candidate.internal (p : R.Candidate c) (u : R.Metadata) (k : R.Dynamics)
    (a : R.Payments A) (j : ¬t.AboveKappa) (g : R.Large (!t.source c.block c.label)
      (R.index c.start) c.pos (R.data.Tail c.block c.start)) : R.Assigned c :=
  t.internal_rule j (p.record k) (p.tail_large u a j g)

end Run
end
end OrdinalRecursion.Long
