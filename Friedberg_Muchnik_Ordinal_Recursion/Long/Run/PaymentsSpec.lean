module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Events
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Monotone
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.Dynamics

namespace OrdinalRecursion.Long.Run

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} (R : Run t d)

def Actual (e : Event β ρ) : Prop :=
  ∃ y q : Block β,
    t.Declared (R.step e.time) (obj h (R.index e.time)) (Eval.tag h e.kind.val) (blockObj h y)
      (t.labelObj e.label) (blockObj h q) (blockObj h e.block) ∧
    e.index = R.index e.time ∧
    boolObj h e.side = t.eventSide (R.step e.time) (Eval.tag h e.kind.val) ∧
    obj h e.birth = t.eventBirth (R.step e.time) (Eval.tag h e.kind.val)
      (blockObj h y) (t.labelObj e.label)

def Paid (i : Bool) (n : StrictCofinalityIndex β) (U : Obj β) : Prop :=
  ∃ e, R.Actual e ∧ e.side = i ∧ e.time = n ∧ ∃ x, R.respond e x ∧ Mem x U

structure Payments (A : Bool → Obj β → Prop) : Prop where
  native : ∀ i, Native1 Mem (A i)
  accounts : R.ledger.Accounts A
  inside : ∀ x, R.ledger.inside x ↔ Cut (projectum β) x
  one : R.ledger.one = oneObj h
  display : R.ledger.DisplayRule Mem Mem
  index_mono : Monotone R.index
  live : Single.Live h (projectum β) R.live
  scale : RegularScale β R.scale
  event_ledger : ∀ i n x, R.ledger.response i n x ↔
    ∃ e, R.Actual e ∧ e.side = i ∧ e.time = n ∧ R.respond e x
  in_region : ∀ e, R.Actual e → ∀ x, R.respond e x → Mem x (t.eventArea e)
  restraint : ∀ c, R.Commit c → ∀ e, R.Actual e → e.side = (!t.source c.block c.label) →
    c.stop ≤ e.time → ¬Batch.Large h l R.live R.scale R.z (boolObj h e.side)
      (obj h e.index) (meet c.pos (t.eventArea e)) → ∀ x, Mem x c.pos → ¬R.respond e x
  default_request : ∀ c, R.Commit c →
    R.Paid (t.source c.block c.label) c.stop (R.input c.block c.label c.birth)
  archive_request : ∀ c, R.Candidate c → ∀ e, R.Actual e →
    e.side = (!t.source c.block c.label) → c.start < e.time →
    Batch.Large h l R.live R.scale R.z (boolObj h e.side) (obj h e.index)
      (meet c.pos (t.eventArea e)) → ∃ x, R.respond e x ∧ Mem x c.pos
  primary_request : ∀ c, R.Candidate c → R.Assigned c →
    R.Paid (!t.source c.block c.label) c.start c.pos
  hit_request : ∀ c, R.ToHit c → R.Paid (!t.source c.block c.label) c.stop c.pos

variable {R} {A : Bool → Obj β → Prop} {i : Bool} {n : StrictCofinalityIndex β} {U W : Obj β}

theorem large_iff (live : Single.Live h (projectum β) R.live) (scale : RegularScale β R.scale) :
    R.Large i n U (fun x => Mem x W) ↔
      Batch.Large h l R.live R.scale R.z (boolObj h i) (obj h n) (meet U W) := by
  constructor
  · rintro ⟨V, g, e⟩
    exact large_weaken h l live scale (fun x v => mem_meet.mpr (g x v)) e
  · exact fun e => ⟨_, fun _ => mem_meet.mp, e⟩

theorem Payments.large (a : R.Payments A) : R.Large i n U (fun x => Mem x W) ↔
    Batch.Large h l R.live R.scale R.z (boolObj h i) (obj h n) (meet U W) :=
  large_iff a.live a.scale

end
end OrdinalRecursion.Long.Run
