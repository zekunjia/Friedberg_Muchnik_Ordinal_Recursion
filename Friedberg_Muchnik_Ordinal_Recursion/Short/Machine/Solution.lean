module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Machine.Empty
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Machine.Ledger
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Run.Consequences

@[expose] public section

namespace OrdinalRecursion.Short
namespace Machine
open Order Ordinal Schedule Addresses Single High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

variable {h l} {B : Base h l} (D : Machine B)

variable {i : Bool} {m n t b a q r : StrictCofinalityIndex β} {x u U V : Obj β}

theorem reserve (f : D.run.finish a b m U V) :
    (∃ q n, B.Visit a q n m ∧ D.run.Birth B a n b ∧ D.run.Unfinished a b n ∧
      D.run.Test B a b q n U V ∧ ∀ x, ¬D.run.ledger.response (!Base.side h (first a)) n x) ∧
    (∃ x, Mem x (B.row (D.mark b)) ∧ D.run.ledger.response (Base.side h (first a)) m x) ∧
    (∀ x, ¬D.run.ledger.response (!Base.side h (first a)) m x) ∧ ¬B.Primary m := by
  obtain ⟨n, p, rfl, e, rfl, rfl⟩ := f
  obtain ⟨on, _, j, u, c, z⟩ := p.data
  obtain rfl := (obj_eq h _ _).1 (c.read.2.2.2.1.symm.trans e)
  obtain ⟨av, test⟩ := (c.test_iff on).mp z
  exact ⟨⟨query n, n, (B.visit_iff _ _ _ _).2 ⟨on, rfl, rfl, p.next_eq⟩, c.born on,
    av, test, p.no_primary⟩, p.nonempty c, p.not_opposite, after on p.next_eq⟩

theorem threshold (p : D.run.ledger.response i t x) (w : Mem x (B.row r))
    (low : D.mark n < r) (lt : n < t) :
    ∃ v W a, D.Sends t i v W a ∧ Mem (marker (D.info n)) v := by
  have e : side (D.info t) = boolObj h i := p.1
  rw [(D.tags n).2.1, D.mark_eq]
  by_cases on : B.Primary t
  · obtain ⟨b, u, c⟩ := D.primary on
    obtain rfl := (bit_eq h _ _).1 (c.read.2.2.1.symm.trans e)
    rcases c.2.2 with ⟨_, s⟩ | ⟨_, f⟩
    · exact ⟨_, _, _, s, (D.mark_eq t).symm ▸ (obj_mem h _ _).2 (D.mark_lt lt)⟩
    · have y : Mem x (D.responseAt t) := p.2
      rw [(D.program _).2 _ f] at y
      exact (mem_not_zero h x y).elim
  obtain ⟨j, b, u, g, c, _, z⟩ := D.secondary_row on p.2
  obtain rfl := (bit_eq h _ _).1 (g.read.2.2.2.symm.trans e)
  have eq := (obj_eq h _ _).1 ((D.action p.2 w).symm.trans (D.action p.2 z))
  exact ⟨_, _, _, g.2, (g.old_eq c).symm ▸ (obj_mem h _ _).2 (eq ▸ low)⟩

theorem protect (f : D.run.finish a b m U V) (v : B.Visit a q n m) (lt : m < t)
    (xu : Mem x U) (w : Mem x (B.row r)) (low : D.mark n < r)
    (p : D.run.ledger.response (!Base.side h (first a)) t x) : False := by
  obtain ⟨j, g, rfl, _, rfl, rfl⟩ := f
  obtain rfl := next_injective h (g.next_eq.trans v.reserve_eq.symm)
  obtain ⟨_, y, b', u, c, z⟩ := g.data
  have l' := g.before.trans lt
  obtain ⟨s, W, a, k, d⟩ := D.threshold p w low l'
  obtain ⟨J, hj, cmd⟩ := k.out
  have e := c.read
  have sent := e.2.2.2.2.2.mpr z
  have zero := (D.no_row _).2 y
  have arch := (D.info_ok _).2.2.2 e.1 sent zero
  have old : Protect h l (D.info j) (boolObj h (!Base.src h j)) s :=
    ⟨e.1, sent, e.2.2.1, zero, d⟩
  have key : D.E (support (D.info j)) (B.pos j) := e.2.2.2.2.1.symm ▸ c.1
  exact hj.protects h l (D.answer cmd) D.present l' (D.info_ok j).1 (D.row_at l')
    old arch.2.1 key x p.2 xu

theorem local_rules : D.run.Local B (fun i => D.A (boolObj h i)) where
  native := fun i => D.sol.native _
  accounts := D.accounts
  inside := fun _ => Iff.rfl
  one := rfl
  located := fun _ _ _ a => D.located a.2
  exclusions := fun _ q _ e _ _ lt _ => D.exclusions q e lt
  history := D.histories
  marked := fun _ _ _ lt => ⟨fun _ => D.mark_lt lt, fun _ _ p _ w => D.action_lt lt p.2 w⟩
  primary := fun _ on _ _ p => D.primary_row on p.2
  other := by
    intro t off i x p
    obtain ⟨n, b, u, f, c, _, z⟩ := D.secondary_row off p.2
    exact ⟨_, _, _, _, f.finish c, (bit_eq h _ _).1 (f.read.2.2.2.symm.trans p.1), z⟩
  attempt := fun _ _ _ _ _ _ _ => D.attempt
  unique := fun _ _ _ _ _ _ _ _ _ => D.finish_unique
  reserve := fun _ _ _ _ _ => D.reserve
  protect := fun _ _ _ _ _ f _ _ v _ mt _ x _ => D.protect f v mt x

end Machine

universe u
theorem solution {β : Ordinal.{u}} (h : Order.IsSuccLimit β) (l : CofBelow β)
    (s : theta β ≤ kappa β) :
    DisagreementAt h (codedTable h) := by
  obtain ⟨B⟩ := base h l s
  obtain ⟨D⟩ := machine B
  exact D.local_rules.result

end OrdinalRecursion.Short
