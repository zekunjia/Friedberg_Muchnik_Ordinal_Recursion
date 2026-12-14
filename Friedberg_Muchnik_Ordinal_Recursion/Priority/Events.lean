module

public import Friedberg_Muchnik_Ordinal_Recursion.Priority.Core
public import Friedberg_Muchnik_Ordinal_Recursion.Priority.Schedule

namespace OrdinalRecursion.Priority

@[expose] public section

universe u

variable {α κ β γ : Type u}

structure Offer (α κ β γ : Type u) where
  block : β
  label : γ
  birth : κ
  start : κ
  stop : κ
  q : β
  pos : α
  neg : α

structure Event (α κ β γ : Type u) where
  block : β
  origin : γ
  time : κ
  index : κ
  side : Bool
  region : α → Prop

structure LongData (α κ β γ : Type u) where
  ledger : Ledger α κ
  clock : Clock κ
  sideIndex : Bool → κ
  index : κ → κ
  ready : β → γ → κ → Prop
  shown : κ → β → α → α → α → Prop
  matrix : α → α → α → α → α → Prop
  earlier : α → α → Prop
  marked : Prop
  base : κ
  blockSet : β → α → Prop
  row : β → γ → κ → α → Prop
  input : β → γ → κ → α
  valid : β → γ → Prop
  source : β → γ → Bool
  code : β → γ → α
  born : β → γ → κ → Prop
  finish : β → γ → κ → κ → Prop
  bit : β → γ → κ → γ → Prop
  report : β → γ → Event α κ β γ → Prop
  occurs : Event α κ β γ → Prop
  response : Event α κ β γ → α → Prop
  request : Event α κ β γ → α → Prop
  large : Bool → κ → α → (α → Prop) → Prop
  offer : Offer α κ β γ → Prop
  assigned : Offer α κ β γ → Prop
  toHit : Offer α κ β γ → Prop
  sent : Offer α κ β γ → β → Prop
  commit : Offer α κ β γ → Prop
  openAt : β → κ → Prop
  shut : β → Prop
  stopped : β → κ → Prop

namespace LongData

variable (D : LongData α κ β γ)

def src (c : Offer α κ β γ) : Bool := D.source c.block c.label

def test (c : Offer α κ β γ) : α := D.input c.block c.label c.birth

def Bit (y : β) (b : γ) (m : κ) : Prop := ∃ r, D.finish y b r m

variable [LinearOrder κ] [LinearOrder β] [LinearOrder γ]

def Named (y : β) (b : γ) : Prop := ∃ n, ∀ t, n ≤ t → D.ready y b t

def Agrees (y : β) (b : γ) (m : κ) : Prop :=
  ∀ t a, t ≤ m → a < b → (D.bit y b t a ↔ D.Bit y a t)

def Copies (y : β) (b : γ) (m : κ) (c : γ) : Prop :=
  ∀ t a, t ≤ m → a < b → D.bit y b t a → D.bit y c t a

def Hit (y : β) (b : γ) (m : κ) (i : Bool) (x : α) : Prop :=
  ∃ c, D.valid y c ∧ b < c ∧ D.source y c = i ∧ D.bit y c m b ∧
    D.Copies y b m c ∧ D.row y c D.base x

def Tail (y : β) (n : κ) (x : α) : Prop :=
  ∃ b r, n < r ∧ D.row y b r x

def Injury (y : β) (b : γ) (m : κ) : Prop :=
  ∃ a, a < b ∧ D.Bit y a m

def Permanent (y : β) (b : γ) (r : κ) : Prop :=
  D.born y b r ∧ (¬ D.marked → ∀ m, r < m → ¬ D.Injury y b m)

def Review (y : β) (b : γ) (m : κ) (d : Event α κ β γ) : Prop :=
  (d.block < y ∧ (m < d.time ∨ (D.marked ∧ m = d.time))) ∨
    (D.marked ∧ d.block = y ∧ d.origin < b ∧ m ≤ d.time)

def Exact (y : β) (b : γ) : Prop :=
  (∀ m d, D.Review y b m d → (D.report y b d ↔ D.occurs d)) ∧
  (D.marked → ∀ m, D.Agrees y b m)

def ClosedCut (y : β) : Prop :=
  (∀ c x, D.sent c x → c.block < y → c.q < y → x < y) ∧
  ∀ c, D.commit c → c.block < y → c.q < y

def Candidate (R : α → α → Prop) (T : α → α → α → α → α → Prop)
    (empty : α) (c : Offer α κ β γ) : Prop :=
  D.offer c ∧ c.start < c.stop ∧ T (D.code c.block c.label) (D.test c) empty c.pos c.neg ∧
    D.ledger.Pass R (!D.src c) c.start c.pos c.neg

def Eligible (R : α → α → Prop) (T : α → α → α → α → α → Prop)
    (empty : α) (c : Offer α κ β γ) : Prop :=
  D.Candidate R T empty c ∧ ¬ D.assigned c ∧
    D.ledger.Pass R (!D.src c) c.stop c.pos c.neg ∧
    ∀ d, D.Review c.block c.label c.stop d → d.side = (!D.src c) →
      D.report c.block c.label d → ¬ D.large d.side d.index c.pos d.region

def MarkedEvent (d : Event α κ β γ) : Prop :=
  D.valid d.block d.origin ∧ D.Agrees d.block d.origin d.time ∧
  ((D.finish d.block d.origin D.base d.time ∧
    d.side = D.source d.block d.origin ∧
    ∀ x, d.region x → D.row d.block d.origin D.base x) ∨
   ((∀ t, t ≤ d.time → ¬ D.Bit d.block d.origin t) ∧
    d.side = (!D.source d.block d.origin) ∧
    ∀ x, d.region x → D.Hit d.block d.origin d.time d.side x))

def ChangingEvent (d : Event α κ β γ) : Prop :=
  (∀ x, d.region x → D.Tail d.block d.time x) ∨
    ∃ r, D.finish d.block d.origin r d.time ∧
      d.side = D.source d.block d.origin ∧
      ∀ x, d.region x → D.row d.block d.origin r x

section Hit

omit [LinearOrder β]

variable {D} {y : β} {a b c : γ} {m t : κ} {i : Bool} {x : α}

theorem Agrees.copies (h : D.Agrees y b m) (h' : D.Agrees y c t)
    (hbc : b < c) (hmt : m ≤ t) : D.Copies y b m c := by
  intro s a hsm hab hs
  exact (h' s a (le_trans hsm hmt) (lt_trans hab hbc)).mpr ((h s a hsm hab).mp hs)

theorem Copies.trans (h : D.Copies y a m b) (h' : D.Copies y b t c)
    (hab : a < b) (hmt : m ≤ t) : D.Copies y a m c := by
  intro s v hsm hva hs
  exact h' s v (le_trans hsm hmt) (lt_trans hva hab) (h s v hsm hva hs)

theorem Hit.nested (hx : D.Hit y c t i x)
    (hb : D.Agrees y b m) (hc : D.Agrees y c t)
    (hbc : b < c) (hmt : m ≤ t) (hf : D.Bit y b m) :
    D.Hit y b m i x := by
  obtain ⟨d, hv, hcd, hs, _, hcopy, hrow⟩ := hx
  exact ⟨d, hv, lt_trans hbc hcd, hs,
    hcopy m b hmt hbc ((hc m b hmt hbc).mpr hf),
    (hb.copies hc hbc hmt).trans hcopy hbc hmt, hrow⟩

theorem MarkedEvent.subset_hit {d : Event α κ β γ} (hd : D.MarkedEvent d)
    (hbc : b < d.origin) (hmt : m ≤ d.time)
    (hb : D.Agrees d.block b m) (hf : D.Bit d.block b m) :
    ∀ x, d.region x → D.Hit d.block b m d.side x := by
  intro x hx
  obtain ⟨hv, hc, hkind⟩ := hd
  rcases hkind with ⟨_, hs, hrow⟩ | ⟨_, _, hhit⟩
  · exact ⟨d.origin, hv, hbc, hs.symm, (hc m b hmt hbc).mpr hf,
      hb.copies hc hbc hmt, hrow x hx⟩
  · exact (hhit x hx).nested hb hc hbc hmt hf

end Hit

end LongData

end

end OrdinalRecursion.Priority
