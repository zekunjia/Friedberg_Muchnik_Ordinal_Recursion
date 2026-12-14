module

public import Friedberg_Muchnik_Ordinal_Recursion.LongEventView
public import Friedberg_Muchnik_Ordinal_Recursion.LongSlots
public import Friedberg_Muchnik_Ordinal_Recursion.LongColumns
public import Friedberg_Muchnik_Ordinal_Recursion.LongDecisionLaws

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}

structure Run (t : Labels h l ρ) (d : Displays h) where
  step : Tick β → Input β
  index : Tick β → Tick β
  ledger : Priority.Ledger (Obj β) (Tick β)
  column : Tick β → Obj β
  respond : Event β ρ → Obj β → Prop
  mat : Obj β → Obj β → Obj β → Obj β → Obj β → Prop
  live : Single.LiveMap β
  scale : Ordinal.{u} → Ordinal.{u}
  z : Obj β

namespace Run

variable {t : Labels h l ρ} {d : Displays h} (R : Run t d)

noncomputable def input (y : Block β) (b : Set.Iio ρ) (r : Tick β) : Obj β :=
  branch t.marked (row h l (blockObj h y) (t.labelObj b) (obj h r))
    (Long.column h l (blockObj h y) (t.labelObj b) (obj h r) (R.column r))

def Visit (y : Block β) (b : Set.Iio ρ) (n : Tick β) : Prop :=
  (R.step n).Visited (blockObj h y) (t.labelObj b)

def Birth (y : Block β) (b : Set.Iio ρ) (n r : Tick β) : Prop :=
  RowAt (R.step n).births (Eval.pair (blockObj h y) (t.labelObj b)) (obj h r)

def Born (y : Block β) (b : Set.Iio ρ) (r : Tick β) : Prop :=
  (t.marked ∧ r = start h) ∨ (¬t.marked ∧ R.Visit y b r ∧ R.Birth y b r r)

def Chosen (y : Block β) (b : Set.Iio ρ) (m : Tick β) (q : Block β) : Prop :=
  t.Chosen (R.step m) (obj h (R.index m)) (blockObj h y) (t.labelObj b) (blockObj h q)

def Finish (y : Block β) (b : Set.Iio ρ) (r m : Tick β) : Prop :=
  ∃ q, R.Chosen y b m q ∧ R.Birth y b m r

def Bit (y : Block β) (b : Set.Iio ρ) (m : Tick β) : Prop :=
  ∃ r, R.Finish y b r m

def Injury (y : Block β) (b : Set.Iio ρ) (m : Tick β) : Prop :=
  ∃ a, a < b ∧ R.Bit y a m

def Closed (y : Block β) (m : Tick β) : Prop :=
  t.Closed (R.step m) (obj h (R.index m)) (blockObj h y)

def Shut (y : Block β) : Prop := ∃ m, R.Closed y m

def OpenAt (y : Block β) (m : Tick β) : Prop :=
  t.BlockOK y ∧ t.Active (R.step m) (blockObj h y) (t.outerTable (R.step m) (obj h (R.index m)))

def Stopped (y : Block β) (m : Tick β) : Prop :=
  ¬t.BlockOK y ∨ (∃ n, n < m ∧ R.Closed y n) ∨ (Reserve h l (obj h m) ∧ R.Closed y m)

def Large (i : Bool) (n : Tick β) (U : Obj β) (W : Obj β → Prop) : Prop :=
  ∃ V, (∀ x, Mem x V → Mem x U ∧ W x) ∧
    Batch.Large h l R.live R.scale R.z (Short.bit h i) (obj h n) V

def Offers (c : Offer β ρ) : Prop :=
  t.valid c.block c.label ∧ R.Visit c.block c.label c.start ∧
    R.Birth c.block c.label c.start c.birth ∧ c.birth ≤ c.start ∧
    (∀ m, m < c.start → ¬R.Finish c.block c.label c.birth m) ∧
    Slots h l (t.source c.block c.label) c.start c.stop ∧
    t.Ready d c.block c.label c.start ∧
    ∃ w, d.Shown c.start c.q (trip c.pos c.neg w) ∧
      R.mat (t.code d c.block c.label) (R.input c.block c.label c.birth) c.pos c.neg w

def Candidate (c : Offer β ρ) : Prop :=
  R.Offers c ∧ R.ledger.Pass Mem (!t.source c.block c.label) c.start c.pos c.neg

def Assigned (c : Offer β ρ) : Prop :=
  t.Assigned (R.step c.start) (obj h (R.index c.start))
    (blockObj h c.block) (t.labelObj c.label) (blockObj h c.q)

def Sent (c : Offer β ρ) (x : Block β) : Prop :=
  R.Candidate c ∧ t.Sent (R.step c.start) (obj h (R.index c.start))
    (blockObj h c.block) (t.labelObj c.label) (blockObj h c.q) (blockObj h x)

def ToHit (c : Offer β ρ) : Prop :=
  R.Candidate c ∧ t.ToHit (R.step c.stop) (obj h (R.index c.stop))
    (blockObj h c.block) (t.labelObj c.label) (blockObj h c.q)

def Commit (c : Offer β ρ) : Prop := R.Candidate c ∧ R.Chosen c.block c.label c.stop c.q

def Reviews (t : Labels h l ρ) (c : Offer β ρ) (e : EventView β ρ) : Prop :=
  (e.block < c.block ∧ (c.stop < e.time ∨ (t.marked ∧ c.stop = e.time))) ∨
    (t.marked ∧ e.block = c.block ∧ e.origin < c.label ∧ c.stop ≤ e.time)

def Eligible (c : Offer β ρ) : Prop :=
  R.Candidate c ∧ ¬R.Assigned c ∧
    R.ledger.Pass Mem (!t.source c.block c.label) c.stop c.pos c.neg ∧
    ∀ e, Reviews (t := t) c e → e.side = (!t.source c.block c.label) →
      t.Report c.block c.label e → ¬R.Large e.side e.index c.pos e.region

end Run
end
end OrdinalRecursion.Long
