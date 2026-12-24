module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongSteps

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal High Eval Schedule LowPriority

universe u

open Chart Decision
namespace Run

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  (d : Run h l) {n : StrictCofinalityIndex β} {b W Y j i q w : Obj β}

private theorem slot (e : Mem j (boxBound h l 3 (size (d.f n)))) :
    Mem j (fst (d.step n).B) := by
  rw [d.starts, launch, fst_pair]
  exact e

private theorem reply (e : Mem j (fst (d.step n).B)) (r : d.rq (d.step n).B j (d.r n) i W) :
    (∃! Y, d.J (d.entry n) j Y) ∧
    ∀ Y, d.J (d.entry n) j Y → Reply h d.F d.rs d.z (d.step n).B (d.r n) i W Y :=
  d.solution.answer _ _ _ _ _ _ _ _ _ _ _ (obj_cut h n) (d.step n).pass (d.step n).installed e r

private theorem requested (e : Mem j (boxBound h l 3 (size (d.f n))))
    (r : d.rq (launch h l (d.f n)) j (d.r n) i W) (v : d.F.Big d.z i (d.r n) W) :
    ¬ positive (d.A i) W := by
  rw [← d.starts] at r
  obtain ⟨⟨Y, t, _⟩, a⟩ := d.reply (d.slot e) r
  intro p
  apply (a Y t).acts v
  apply obj_ext
  intro x
  refine ⟨fun m => ?_, fun m => (mem_not_zero h x m).elim⟩
  have g := p x ((a Y t).subset m)
  have o : Batch.Omitted d.rq d.J (d.entry n) i x :=
    ⟨_, _, _, _, _, _, j, W, Y, rfl, d.slot e, r, t, m⟩
  exact ((d.solution.account i x (d.solution.below i x g)).mpr
    (.inr ⟨_, _, d.installed n, o⟩) g).elim

theorem paid (u : d.Action n b)
    (v : d.F.Big d.z (d.C.side b (obj h n)) (d.r n) (d.C.area (d.f n) b)) :
    ¬ positive (d.A (d.C.side b (obj h n))) (d.C.area (d.f n) b) := by
  obtain ⟨j, e, r⟩ := d.pg.basic _ _ _ (d.width n) (d.bits n) u
  rw [d.time] at r
  exact d.requested e r v

theorem small (u : d.Action n b) (r : d.Reads n q Y)
    (v : positive (d.A (d.C.side b (obj h n))) (fst Y)) :
    ¬ d.F.Big d.z (d.C.side b (obj h n)) (d.r n) (meet (d.C.area (d.f n) b) (fst Y)) := by
  obtain ⟨j, e, g⟩ := d.pg.all _ _ _ _ _ (d.width n) (d.bits n) u (d.input r) r
  rw [d.time] at g
  exact fun p => d.requested e g p (fun x m => v x (mem_meet.mp m).2)

private theorem charged (e : Batch.Omitted d.rq d.J (d.entry n) i w) :
    ∃ b W Y, d.Action n b ∧ i = d.C.side b (obj h n) ∧
      (∀ x, Mem x W → Mem x (d.C.area (d.f n) b)) ∧
      Reply h d.F d.rs d.z (d.step n).B (d.r n) i W Y ∧ Mem w Y := by
  obtain ⟨_, _, _, _, _, _, j, W, Y, g, e, r, f, m⟩ := e
  unfold entry at g
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := Batch.record_inj.mp g
  have a := (d.reply (n := n) e r).2 Y f
  rw [d.starts] at r
  obtain ⟨b, t, p, s⟩ := d.pg.bound _ _ _ _ _ r
  rw [d.time] at p
  exact ⟨b, W, Y, t, p, s, a, m⟩

theorem omission (e : Batch.Omitted d.rq d.J (d.entry n) i w) :
    ∃ b, d.Action n b ∧ i = d.C.side b (obj h n) ∧ Mem w (d.C.area (d.f n) b) := by
  obtain ⟨b, W, Y, a, g, s, p, m⟩ := d.charged e
  exact ⟨b, a, g, s w (p.subset m)⟩

private theorem side_bit (b n : Obj β) : ∃ j, d.C.side b n = boolObj h j := by
  unfold Chart.side Long.branch
  split
  · split
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  · exact has_turn h l n

theorem escape (e : Batch.Omitted d.rq d.J (d.entry n) i w)
    (v : d.C.Protect (d.f n) (d.r n) i q) (r : d.Reads n q Y) (t : Mem w (fst Y)) :
    ∃ b, d.Action n b ∧ i = d.C.side b (obj h n) ∧
      d.F.Big d.z i (d.r n) (meet (d.C.area (d.f n) b) (fst Y)) := by
  obtain ⟨b, W, Z, a, g, s, p, m⟩ := d.charged e
  obtain ⟨j, f⟩ := d.side_bit b (obj h n)
  have eq := g.trans f
  rw [eq] at v
  obtain ⟨k, u, c⟩ := d.pg.save _ _ j _ _ (d.width n) (d.bits n) v (d.input r) r
  rw [← d.starts, ← eq] at c
  refine ⟨b, a, g, d.F.mono d.z i (d.r n) (d.r n) (meet W (fst Y))
    (meet (d.C.area (d.f n) b) (fst Y)) (d.index_short n) (d.index_short n)
    (.inr rfl) (fun x y => mem_meet.mpr ⟨s x (mem_meet.mp y).1, (mem_meet.mp y).2⟩) ?_⟩
  exact not_not.mp fun no => p.avoids k (fst Y) (d.slot u) c no w m t

end Run

end OrdinalRecursion.Splitting.LowLong
