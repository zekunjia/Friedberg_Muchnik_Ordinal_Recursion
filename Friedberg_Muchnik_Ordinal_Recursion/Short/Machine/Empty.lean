module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Machine.Support
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Run.FinalRows

@[expose] public section

namespace OrdinalRecursion.Short.Machine
open Order Ordinal Schedule Addresses Single High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

variable {h l} {B : Base h l} (D : Machine B)

variable {m n t b a q r : StrictCofinalityIndex β} {x u U V : Obj β}

theorem live_full (i s X : Obj β) (g : D.L D.z i s X) (r : StrictCofinalityIndex β) :
    FullSupport (projectum β) (meet (B.row r) X) := by
  have hk := (kappa_lt_projectum h l).le
  have sub := Single.below_domain h l hk
    (W := meet (B.row r) X) (fun x m => ((B.row_mem x r).mp (mem_meet.1 m).1).1)
  obtain ⟨a, ha, rfl⟩ := (cut_iff h (sigmaOneCof_le h) s).1 (D.sol.live.time _ _ _ _ g)
  have b : r.val < projectum β := r.property.trans_le hk
  let f := fun i : Set.Iio (projectum β) =>
    (⟨address a r.val i.val, address_lt h l ha b i.property⟩ : Set.Iio (projectum β))
  have mono : StrictMono f := fun _ _ e => address_strict a r.val e
  have all (j : Set.Iio (projectum β)) : (f j).val.toZFSet ∈ (meet (B.row r) X).val := by
    let x := point h ((f j).property.trans (l.proper h))
    have p : Mem x (B.row r) := (B.read _ _).mpr
      ((row_iff h l hk).mpr ⟨r.val, r.property, rfl, a, ha, j.val, j.property, rfl⟩)
    have q : Layer h (kappa β) x (point h (ha.trans_le (sigmaOneCof_le h))) :=
      (layer_iff h l hk).mpr ⟨a, ha, rfl, r.val, r.property, j.val, j.property, rfl⟩
    exact mem_meet.2 ⟨p, D.sol.live.layers _ _ _ _ g x _ q (ZFSet.mem_irrefl _)⟩
  apply (OrderType.fullSupport_iff h l sub).mpr
  refine (OrderType.length_le h l _).eq_of_not_lt ?_
  intro lt
  let j : Set.Iio (projectum β) := ⟨_, lt⟩
  let z := point h ((f j).property.trans_le (projectum_le h))
  obtain ⟨w, t, _⟩ := OrderType.index_total h l sub
    (show Mem z (meet (B.row r) X) from all j)
  have ge := OrderType.rank_lower h l sub mono all j t
  have small : w.val ∈ j.val.toZFSet := (OrderType.index_range h l).1 ⟨z, t⟩
  exact ZFSet.mem_irrefl _ (ge small)

variable {D}

theorem Follows.nonempty (p : D.Follows m n) (c : D.Chosen n b u) :
    ∃ x, Mem x (B.row (D.mark b)) ∧ D.run.ledger.response (Base.src h n) m x := by
  have send := p.2
  rw [p.old_eq c, testRow_eq h l B] at send
  obtain ⟨_, _, e⟩ := send.out
  have ans := D.answer e
  obtain ⟨X, g, _⟩ := D.sol.live.total D.z (boolObj h (Base.src h n)) _ ans.exposure
  have ne : D.responseAt m ≠ zeroObj h := fun y => (ans.empty X g).1 y (D.live_full _ _ _ g _)
  obtain ⟨x, hx⟩ := member_of_ne h ne
  exact ⟨x, ans.subset hx, p.read.2.2.2, hx⟩

theorem Follows.not_opposite (p : D.Follows m n) (x : Obj β) :
    ¬D.run.ledger.response (!Base.src h n) m x := by
  intro a
  have e := (bit_eq h _ _).mp (p.read.2.2.2.symm.trans a.1)
  cases h₁ : Base.src h n <;> simp [h₁] at e

theorem Follows.no_primary (p : D.Follows m n) (x : Obj β) :
    ¬D.run.ledger.response (!Base.src h n) n x := by
  intro a
  have q : Mem x (D.responseAt n) := a.2
  rw [p.data.2.1] at q
  exact mem_not_zero h x q

variable (D)

theorem attempt (v : B.Visit a q n m) (g : D.run.Birth B a n b)
    (d : D.run.Unfinished a b n) (z : D.run.Test B a b q n U V) :
    (∃ x, Mem x U ∧ D.run.ledger.response (!Base.side h (first a)) n x) ∨
      D.run.finish a b m U V := by
  obtain ⟨on, rfl, rfl, rfl⟩ := (B.visit_iff _ _ _ _).mp v
  obtain ⟨w, ⟨rfl, rfl, _⟩, _⟩ := z.1
  obtain ⟨j, u, c⟩ := D.primary on
  obtain rfl := (c.born on).unique g
  have p := (c.test_iff on).2 ⟨d, z⟩
  by_cases y : D.responseAt n = zeroObj h
  · have f := (D.follows_iff (next h n) n).2 ⟨rfl, on, c.read.2.2.2.2.2.mpr p, y⟩
    exact .inr (f.finish c)
  obtain ⟨x, e⟩ := member_of_ne h y
  have s := (c.2.2.resolve_right fun a => a.1 p).2
  exact .inl ⟨x, ((tail_eq h l _ _ _).1 (s.subset e)).1, c.read.2.2.1, e⟩

end OrdinalRecursion.Short.Machine
