module

public import Friedberg_Muchnik_Ordinal_Recursion.PairExecution
public import Friedberg_Muchnik_Ordinal_Recursion.LongClockMembers
public import Friedberg_Muchnik_Ordinal_Recursion.LongRequestLarge

namespace OrdinalRecursion.Long.Run

@[expose] public section

open Order Ordinal Schedule ZFSet

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d}
  {E A : Obj β → Obj β → Prop} {T : Ordinal.{u} → Ordinal.{u}}
  {L : Single.LiveMap β} {O : Batch.Omissions β} {P : Single.Instruction β}
  {z : Obj β} {M : Single.Step β} {J : Batch.Responses β}
  {raw : Tick β → Obj β} {mat : Obj β → Obj β → Obj β → Obj β → Obj β → Prop}
  {i : Bool} {m n : Tick β} {x y W : Obj β} {c : Offer β ρ} {e : Event β ρ}

variable {s Y : Obj β}

namespace Execution

variable (a : Execution R E T L O P z A M J mat raw)
include a

theorem response_iff :
    R.ledger.response i n x ↔ ∃ s W Y,
      Mem s (High.fst (prepare h l (R.step n))) ∧
      t.Request d (prepare h l (R.step n)) s (obj h (R.index n)) (Short.bit h i) W ∧
      J (raw n) s Y ∧ Mem x Y := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, eq, _⟩ := a.stage n
  rw [a.response]
  constructor
  · rintro ⟨_, _, _, _, _, _, s, W, Y, m, hs, rq, g, mem⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := Batch.record_inj.mp (eq.symm.trans m)
    exact ⟨s, W, Y, hs, rq, g, mem⟩
  · rintro ⟨s, W, Y, hs, rq, g, mem⟩
    exact ⟨_, _, _, _, _, _, s, W, Y, eq, hs, rq, g, mem⟩

theorem answer (hs : Mem s (High.fst (prepare h l (R.step n))))
    (rq : t.Request d (prepare h l (R.step n)) s (obj h (R.index n)) (Short.bit h i) W) :
    ∃ H χ, O z H (Short.bit h i) = R.ledger.Prior i n ∧
    (∃! Y, J (raw n) s Y) ∧ ∀ Y, J (raw n) s Y →
      Batch.Answer h l T (t.Restrain d) (d.Display l) L O z H
        (prepare h l (R.step n)) (obj h (R.index n)) χ (Short.bit h i) W Y := by
  obtain ⟨H, χ, _, _, _, _, _, m, _, prior, eq, pass⟩ := a.stage n
  refine ⟨H, χ, prior i, ?_⟩
  rw [eq]
  exact a.solution.answer _ _ _ _ _ _ _ _ _ _ _ (obj_cut _ _) pass m hs rq

theorem in_region (e : Event β ρ) (x : Obj β) (r : R.respond e x) : Mem x (t.eventArea e) := by
  obtain ⟨_, _, Y, m, q, sub, g, v⟩ := (a.respond _ _).mp r
  obtain ⟨_, _, _, _, p⟩ := a.answer m q
  exact sub x ((p Y g).subset v)

theorem display (u : R.Metadata) (b : R.Connections) :
    R.ledger.DisplayRule Mem Mem := by
  intro i V
  obtain ⟨q, n, f⟩ := d.displays_all V
  refine ⟨n, ?_⟩
  intro m le x mv inside no first hit
  have vis := (d.read_iff l _ _ _).mpr (f m le)
  have mq := u.shown _ _ (d.read_at l vis).1
  rw [← u.table m] at vis
  obtain ⟨k, v⟩ := d.display_exists l (b.width m) mq vis
  obtain ⟨s, W, Y, hs, rq, g, my⟩ := a.response_iff.mp hit
  obtain ⟨H, χ, eq, _, p⟩ := a.answer hs rq
  refine (p Y g).protects _ _ _ k v ?_ my
  rw [eq]
  have cut := (a.inside _).mp inside
  exact ⟨cut, mv, no, fun y e h => first y e h
    ((a.inside _).mpr ((isOrdinal_toZFSet _).isTransitive.mem_trans e cut))⟩

theorem exists_hit (hs : Mem s (High.fst (prepare h l (R.step n))))
    (rq : t.Request d (prepare h l (R.step n)) s (obj h (R.index n)) (Short.bit h i) W)
    (big : Batch.Large h l R.live R.scale R.z (Short.bit h i) (obj h (R.index n)) W) :
    ∃ Y x, J (raw n) s Y ∧ Mem x Y ∧ Mem x W := by
  obtain ⟨_, _, _, ⟨Y, v, _⟩, p⟩ := a.answer hs rq
  rw [a.live, a.scale, a.descriptor] at big
  obtain ⟨x, mx⟩ : ∃ x, Mem x Y := by
    by_contra! no
    apply (p Y v).acts big
    exact obj_ext fun x => iff_of_false (no x) (show ¬Mem x (zeroObj h) by
      change ¬x.val ∈ (0 : Ordinal.{u}).toZFSet
      rw [toZFSet_zero]
      exact notMem_empty _)
  exact ⟨Y, x, v, mx, (p Y v).subset mx⟩

theorem restraint (scale : RegularScale β T) (u : R.Metadata) (b : R.Connections)
    (cc : R.Commit c) (ac : R.Actual e) (side : e.side = (!t.source c.block c.label))
    (le : c.stop ≤ e.time)
    (small : ¬Batch.Large h l R.live R.scale R.z (Short.bit h e.side)
      (obj h e.index) (meet c.pos (t.eventArea e))) (hx : Mem x c.pos) (resp : R.respond e x) :
    False := by
  obtain ⟨_, _, _, idx, _⟩ := ac
  have past : (R.step e.time).Held (Short.bit h e.side) (blockObj h c.q) ∨
      Short.bit h e.side = (R.step e.time).dst ∧ ∃ y b,
        t.Chosen (R.step e.time) (obj h (R.index e.time)) y b (blockObj h c.q) := by
    rw [side]
    rcases le.eq_or_lt with eq | lt
    · rw [← eq]
      exact .inr ⟨(cc.1.stop_dst u).symm, _, _, cc.2⟩
    · exact .inl (b.held c cc _ lt)
  have he := cc.1.slot.lt.le.trans le
  have read := cc.1.later he
  rw [← u.table _] at read
  obtain ⟨k, hk, rs⟩ := t.restrain_exists d (b.width _) (u.bit_mem _ _) (cc.1.present u he)
    (Short.bit_mem _ _) past read
  obtain ⟨s, W, Y, hs, rq, sub, g, my⟩ := (a.respond _ _).mp resp
  obtain ⟨_, _, _, _, p⟩ := a.answer hs rq
  apply (p Y g).avoids k c.pos hk rs _ x my hx
  intro large
  rw [idx, a.live, a.scale, a.descriptor] at small
  exact small (large_weaken h l a.solution.env.live scale (fun y m =>
    mem_meet.mpr ⟨(mem_meet.mp m).2, sub y (mem_meet.mp m).1⟩) large)

end Execution

end

end OrdinalRecursion.Long.Run
