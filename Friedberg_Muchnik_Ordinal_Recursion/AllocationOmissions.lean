module

public import Friedberg_Muchnik_Ordinal_Recursion.AllocationResponses
public import Friedberg_Muchnik_Ordinal_Recursion.PriorityCore

namespace OrdinalRecursion.Allocation.Plan

@[expose] public section

universe u v w x

open OrdinalRecursion.Priority

variable {α κ : Type u} {T : Type v} {Q : Type w} {P : Type x}
  [LinearOrder T] [LinearOrder P] [WellFoundedLT P] [WellFoundedLT T]
  (a : Plan α T Q P) (b : Program α T Q) (step : Q → κ)

def ledger : Ledger α κ where
  inside := a.below
  one := a.one
  response i n y := ∃ q, b.genuine q ∧ a.side q = i ∧ step q = n ∧ a.response b q y

theorem ledger_accounts [NoMaxOrder T] (h : a.implements b) :
    (a.ledger b step).Accounts a.A := by
  intro i y
  constructor
  · intro hy
    have hn (he : y = a.one ∨ ∃ q, b.genuine q ∧ a.side q = i ∧ a.response b q y) :=
      ((a.response_account b h i y).mpr he).2 hy
    refine ⟨a.A_below hy, fun he => hn (Or.inl he), ?_⟩
    rintro _ ⟨q, hg, hi, _, hq⟩
    exact hn (Or.inr ⟨q, hg, hi, hq⟩)
  · rintro ⟨hb, ho, hr⟩
    by_contra hn
    rcases (a.response_account b h i y).mp ⟨hb, hn⟩ with he | ⟨q, hg, hi, hq⟩
    · exact ho he
    · exact hr (step q) ⟨q, hg, hi, rfl, hq⟩

theorem ledger_located {i : Bool} {n : κ} {y : α}
    (hy : (a.ledger b step).response i n y) : a.D y := by
  obtain ⟨q, _, _, _, hq⟩ := hy
  exact ((a.live_iff _ _ _).mp (a.response_mem b hq).2).1

variable [LinearOrder κ]

def priorRanks (i : Bool) (n : κ) (p : P) : Prop :=
  b.genuine (a.request p) ∧ a.hand p = i ∧ step (a.request p) < n

noncomputable def priorMap (i : Bool) (n : κ) :
    Option (Subtype (a.priorRanks b step i n)) → Option α
  | none => some a.one
  | some p => pick fun y => a.assignment p.val = some y ∧ ¬ b.blocked (a.request p.val) y

theorem priorMap_exact (i : Bool) (n : κ) (y : α) :
    (a.ledger b step).Prior i n y ↔ ∃ c, a.priorMap b step i n c = some y := by
  constructor
  · rintro (he | ⟨t, ht, q, hg, hi, hstep, ⟨p, rfl, hp⟩, hb⟩)
    · exact ⟨none, congrArg some he.symm⟩
    · let r : Subtype (a.priorRanks b step i n) :=
        ⟨p, hg, hi, hstep.trans_lt ht⟩
      obtain ⟨z, hz⟩ := pick_some (X := fun z => a.assignment p = some z ∧
        ¬ b.blocked (a.request p) z) ⟨y, hp, hb⟩
      exact ⟨some r, hz.trans ((pick_spec hz).1.symm.trans hp)⟩
  · rintro ⟨_ | ⟨p, hg, hi, ht⟩, hc⟩
    · exact Or.inl (Option.some.inj hc).symm
    · obtain ⟨hp, hb⟩ := pick_spec hc
      exact Or.inr ⟨_, ht, a.request p, hg, hi, rfl, ⟨p, rfl, hp⟩, hb⟩

theorem prior_fits (i : Bool) (n : κ) :
    Fits ((a.ledger b step).Prior i n) (Option (Subtype (a.priorRanks b step i n))) :=
  fits_of_cover (a.priorMap b step i n) (fun y => (a.priorMap_exact b step i n y).mp)

theorem not_covered (i : Bool) (n : κ) (X : α → Prop)
    (h : ¬ Fits X (Option (Subtype (a.priorRanks b step i n)))) :
    ∃ y, X y ∧ ¬ (a.ledger b step).Prior i n y := by
  by_contra hn
  apply h
  apply (a.prior_fits b step i n).restrict
  intro y hy
  by_contra hp
  exact hn ⟨y, hy, hp⟩

theorem uncovered_position {I : Type*} [LT I] [WellFoundedLT I]
    (i : Bool) (n : κ) (e : I → α) (valid : I → Prop)
    (hinj : ∀ j k, valid j → valid k → e j = e k → j = k)
    (h : ¬ Fits valid (Option (Subtype (a.priorRanks b step i n)))) :
    ∃ j, valid j ∧ ¬ (a.ledger b step).Prior i n (e j) ∧
      ∀ k, k < j → valid k → (a.ledger b step).Prior i n (e k) := by
  let X := {j | valid j ∧ ¬ (a.ledger b step).Prior i n (e j)}
  have hx : X.Nonempty := by
    by_contra hn
    obtain ⟨g, hg⟩ := a.prior_fits b step i n
    have hev (j : Subtype valid) : (a.ledger b step).Prior i n (e j.val) := by
      by_contra hbad
      exact hn ⟨j.val, j.property, hbad⟩
    apply h
    refine ⟨fun j => g ⟨e j.val, hev j⟩, fun j k hjk => ?_⟩
    exact Subtype.ext (hinj _ _ j.property k.property
      (congrArg (fun y : Subtype ((a.ledger b step).Prior i n) => y.val) (hg hjk)))
  obtain ⟨j, ⟨hj, hm⟩, hmin⟩ := wellFounded_lt.has_min X hx
  refine ⟨j, hj, hm, fun k hk hv => ?_⟩
  by_contra hprior
  exact hmin k ⟨hv, hprior⟩ hk

def DisplaySlots (R earlier : α → α → Prop) : Prop :=
  ∀ i V, ∃ n, ∀ m, n ≤ m → ∀ y, R y V → a.below y → ¬ (a.ledger b step).Prior i m y →
    (∀ x, earlier x y → R x V → a.below x → (a.ledger b step).Prior i m x) →
    ∀ q, b.genuine q → a.side q = i → step q = m →
      ∃ j t, b.active q j t ∧ ∀ x, b.U q j x ↔ x = y

theorem ledger_displayRule {R earlier : α → α → Prop} (hd : a.DisplaySlots b step R earlier) :
    (a.ledger b step).DisplayRule R earlier := by
  intro i V
  obtain ⟨n, hn⟩ := hd i V
  refine ⟨n, ?_⟩
  rintro m hm y hy hb hp hmin ⟨q, hg, hi, he, hq⟩
  obtain ⟨j, _, ht, hu⟩ := hn m hm y hy hb hp hmin q hg hi he
  exact a.response_avoids b ht hq ((hu y).mpr rfl)

theorem negative_bound [NoMaxOrder T] [WellFoundedLT κ]
    (h : a.implements b) {R earlier : α → α → Prop}
    (hd : a.DisplaySlots b step R earlier) (hw : WellFounded earlier) :
    (a.ledger b step).NegativeBound R a.A :=
  (a.ledger_displayRule b step hd).negativeBound (a.ledger_accounts b step h) hw wellFounded_lt

theorem preserve [NoMaxOrder T] (h : a.implements b) {R : α → α → Prop}
    {i : Bool} {n : κ} {U V : α} (hp : (a.ledger b step).Pass R i n U V)
    (hf : ∀ q, b.genuine q → a.side q = i → n ≤ step q →
      ∃ j t, b.active q j t ∧ ∀ y, R y U → b.U q j y) :
    H R (a.A i) U V := by
  apply hp.preserve (a.ledger_accounts b step h)
  rintro m hm y hy ⟨q, hg, hi, he, hq⟩
  obtain ⟨j, _, ht, hu⟩ := hf q hg hi (he.symm ▸ hm)
  exact a.response_avoids b ht hq (hu _ hy)

end

end OrdinalRecursion.Allocation.Plan
