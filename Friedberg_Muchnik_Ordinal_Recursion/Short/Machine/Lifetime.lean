module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Machine.Decode

@[expose] public section

namespace OrdinalRecursion.Short.Machine
open Order Ordinal Schedule Addresses Single High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

variable {h l} {B : Base h l} (D : Machine B)

variable {m n t a b : StrictCofinalityIndex β} {u U V : Obj β}

theorem damage (a t : StrictCofinalityIndex β) :
    Damages h l (obj h a) (D.info t) ↔ D.run.Injury a t := by
  constructor
  · rintro ⟨p, e⟩
    obtain ⟨n, f⟩ := (D.tags t).2.2.2.mp p
    have g := f.read.2.2.1
    obtain ⟨b, U, V, z⟩ := (D.finish_hit _ _).2 ⟨p, g⟩
    rw [g, left_at, left_at, obj_mem] at e
    exact ⟨_, _, _, _, z, e⟩
  · rintro ⟨x, b, U, V, z, e⟩
    obtain ⟨v, g⟩ := (D.finish_hit _ _).1 ⟨b, U, V, z⟩
    refine ⟨v, ?_⟩
    rw [g, left_at, left_at, obj_mem]
    exact e

theorem alive (a b n : StrictCofinalityIndex β) :
    (¬∃ s, Mem s (obj h n) ∧ Mem (obj h b) s ∧
      Damages h l (obj h a) (cell h l (D.table n) s)) ↔ D.run.Survives a b n := by
  constructor
  · intro no t bt tn e
    refine no ⟨_, (obj_mem h _ _).2 tn, (obj_mem h _ _).2 bt, ?_⟩
    rwa [D.cell_eq tn, D.damage]
  · rintro g ⟨s, m, u, v⟩
    obtain ⟨t, tn, rfl⟩ := (Schedule.within h).1 m
    rw [D.cell_eq tn, D.damage] at v
    exact g _ ((obj_mem h _ _).1 u) tn v

theorem early (a : StrictCofinalityIndex β) (p : b < n) :
    Eligible h l (obj h n) (D.table n) (obj h a) (obj h b) ↔
      B.Seen a b ∧ D.run.Survives a b n := by
  rw [Eligible, D.alive, D.cell_eq p, obj_eq, obj_mem, ← D.seen]
  simp only [p.ne, p, false_or, true_and, and_assoc]

theorem open_iff (a b n : StrictCofinalityIndex β) :
    Available h l (obj h n) (D.table n) (obj h a) (obj h b) ↔ D.run.Unfinished a b n := by
  constructor
  · rintro g ⟨s, x, y, f⟩
    refine g ⟨_, (obj_mem h _ _).2 y, (obj_mem h _ _).2 x, ?_⟩
    rw [D.cell_eq y, ← D.finish_hit]
    exact f
  · rintro g ⟨s, m, u, v⟩
    obtain ⟨t, tn, rfl⟩ := (Schedule.within h).1 m
    rw [D.cell_eq tn, ← D.finish_hit] at v
    exact g ⟨_, (obj_mem h _ _).1 u, tn, v⟩

variable {D}

theorem Chosen.born (p : D.Chosen n b u) (on : B.Primary n) :
    D.run.Birth B (who n) n b := by
  have g := p.2.1
  have le : b ≤ n := g.2.1.elim (fun e => ((obj_eq h _ _).1 e).le)
    fun e => ((obj_mem h _ _).1 e.1).le
  have f : B.Seen (who n) b ∧ D.run.Survives (who n) b n := by
    rcases le.lt_or_eq with a | rfl
    · exact (D.early _ a).1 g.2.1
    · exact ⟨(B.seen_iff _ _).2 ⟨on, rfl⟩, fun _ a b => (a.not_ge b.le).elim⟩
  refine ⟨le, f.1, f.2, ?_⟩
  intro t lt seen live
  exact g.2.2 _ ((obj_mem h _ _).2 lt) ((D.early _ (lt.trans_le le)).2 ⟨seen, live⟩)

theorem Chosen.marked (p : D.Chosen n b u) (on : B.Primary n) :
    birthMark h l (obj h n) (D.table n) (D.bound n) (obj h b) = obj h (D.mark b) := by
  unfold birthMark
  rcases (p.born on).1.lt_or_eq with a | rfl
  · rw [ite_eq_right (mt (obj_eq h _ _).mp a.ne), D.cell_eq a, (D.tags b).2.1, D.mark_eq]
  · rw [ite_eq_left rfl, D.mark_eq]

theorem Follows.data (p : D.Follows m n) :
    B.Primary n ∧ D.responseAt n = zeroObj h ∧ ∃ b u, D.Chosen n b u ∧ D.Tests n b := by
  obtain ⟨_, on, g, y⟩ := (D.follows_iff _ _).1 p
  obtain ⟨b, u, c⟩ := D.primary on
  exact ⟨on, y, b, u, c, c.read.2.2.2.2.2.mp g⟩

theorem Follows.old_eq (p : D.Follows m n) (c : D.Chosen n b u) :
    D.old m n = obj h (D.mark b) := by
  have lt := (c.born p.data.1).1.trans_lt p.before
  rw [old, oldRow, D.cell_eq p.before, c.read.2.2.2.1, D.cell_eq lt, (D.tags b).2.1, D.mark_eq]

theorem Follows.finish (p : D.Follows m n) (c : D.Chosen n b u) :
    D.run.finish (who n) b m (B.pos n) (B.neg n) :=
  ⟨n, p, rfl, c.read.2.2.2.1, rfl, rfl⟩

theorem Chosen.unfinished (_p : D.Chosen n b u) (g : D.Tests n b) :
    D.run.Unfinished (who n) b n :=
  (D.open_iff _ _ _).1 g.1

end OrdinalRecursion.Short.Machine
