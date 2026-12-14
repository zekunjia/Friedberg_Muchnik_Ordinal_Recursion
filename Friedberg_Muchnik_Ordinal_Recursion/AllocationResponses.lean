module

public import Friedberg_Muchnik_Ordinal_Recursion.Allocation

namespace OrdinalRecursion.Allocation

@[expose] public section

universe u v w x z

variable {α : Type u} {T : Type v} {Q : Type w} {P : Type x}

theorem Fits.restrict {X Y : α → Prop} {I : Type*} (h : Fits X I)
    (hYX : ∀ y, Y y → X y) : Fits Y I := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun y => f ⟨y.val, hYX y.val y.property⟩, ?_⟩
  exact fun _ _ he => Subtype.ext (congrArg (fun y : Subtype X => y.val) (hf he))

theorem fits_of_union {I J : Type*} {X : α → Prop} {Y : J → α → Prop}
    (hcover : ∀ y, X y → ∃ j, Y j y) (h : ∀ j, Fits (Y j) I) : Fits X (J × I) := by
  let index (y : Subtype X) := (hcover y.val y.property).choose
  have member (y : Subtype X) : Y (index y) y.val := (hcover y.val y.property).choose_spec
  let code (j : J) (y : α) (hy : Y j y) := (h j).choose ⟨y, hy⟩
  have unique {j k : J} {a b : α} (ha : Y j a) (hb : Y k b) (he : j = k)
      (hc : code j a ha = code k b hb) : a = b := by
    subst k
    exact congrArg Subtype.val ((h j).choose_spec hc)
  refine ⟨fun y => (index y, code (index y) y.val (member y)), ?_⟩
  intro a b hab
  exact Subtype.ext (unique (member a) (member b) (congrArg Prod.fst hab)
    (congrArg Prod.snd hab))

structure Program (α : Type u) (T : Type v) (Q : Type w) where
  zero : T
  genuine : Q → Prop
  Slot : Q → Type z
  U : (q : Q) → Slot q → α → Prop
  active : (q : Q) → Slot q → T → Prop

namespace Program

variable (b : Program α T Q)

def blocked (q : Q) (y : α) : Prop :=
  ∃ j, b.U q j y ∧ ∃ t, b.active q j t

def release (q : Q) (y : α) (v : T) : Prop :=
  (v = b.zero ∧ ¬ b.genuine q) ∨ ∃ j, b.U q j y ∧ b.active q j v

def first [LT T] (q : Q) (j : b.Slot q) (t : T) : Prop :=
  b.active q j t ∧ ∀ s, s < t → ¬ b.active q j s

theorem first_unique [LinearOrder T] {q : Q} {j : b.Slot q} {s t : T}
    (hs : b.first q j s) (ht : b.first q j t) : s = t :=
  le_antisymm (le_of_not_gt fun h => hs.2 _ h ht.1) (le_of_not_gt fun h => ht.2 _ h hs.1)

end Program

namespace Plan

variable (a : Plan α T Q P) (b : Program α T Q)

def implements : Prop :=
  ∀ q y v, a.released q y v ↔ b.release q y v

def install : Plan α T Q P := { a with announced := fun _ => b.release }

theorem install_implements : (a.install b).implements b :=
  fun _ _ _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨b.zero, h⟩⟩

theorem permanent_iff (h : a.implements b) (q : Q) (y : α) :
    (∀ v, ¬ a.released q y v) ↔ b.genuine q ∧ ¬ b.blocked q y := by
  constructor
  · intro hn
    constructor
    · by_contra hg
      exact hn b.zero ((h _ _ _).mpr (Or.inl ⟨rfl, hg⟩))
    · rintro ⟨j, hu, t, ht⟩
      exact hn t ((h _ _ _).mpr (Or.inr ⟨j, hu, ht⟩))
  · rintro ⟨hg, hn⟩ v hv
    rcases (h _ _ _).mp hv with ⟨_, hbad⟩ | ⟨j, hu, ht⟩
    · exact hbad hg
    · exact hn ⟨j, hu, v, ht⟩

variable [LinearOrder T] [LinearOrder P] [WellFoundedLT P] [WellFoundedLT T]

def response (q : Q) (y : α) : Prop := a.assigned q y ∧ ¬ b.blocked q y

theorem response_mem {q : Q} {y : α} (h : a.response b q y) :
    a.W q y ∧ a.live (a.exposure q) (a.side q) y :=
  ⟨(a.assigned_mem h.1).1, (a.assigned_mem h.1).2.1⟩

theorem response_fits (q : Q) : Fits (a.response b q) {p : P // a.request p = q} :=
  (a.assigned_fits q).restrict (fun _ h => h.1)

theorem response_account [NoMaxOrder T] (h : a.implements b) (i : Bool) (y : α) :
    (a.below y ∧ ¬ a.A i y) ↔ y = a.one ∨
      ∃ q, b.genuine q ∧ a.side q = i ∧ a.response b q y := by
  rw [a.account]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨q, hi, hy, hn⟩
    obtain ⟨hg, hb⟩ := (a.permanent_iff b h q y).mp hn
    exact ⟨q, hg, hi, hy, hb⟩
  · rintro ⟨q, hg, hi, hy, hb⟩
    exact ⟨q, hi, hy, (a.permanent_iff b h q y).mpr ⟨hg, hb⟩⟩

theorem response_avoids {q : Q} {j : b.Slot q} {t : T} (ht : b.active q j t)
    {y : α} (hy : a.response b q y) : ¬ b.U q j y :=
  fun hu => hy.2 ⟨j, hu, t, ht⟩

def loss (q : Q) (j : b.Slot q) (y : α) : Prop :=
  a.W q y ∧ b.U q j y ∧ ∃ t, b.first q j t ∧ a.live t (a.side q) y

theorem blocked_mem_loss (h : a.implements b) {q : Q} (hg : b.genuine q)
    {y : α} (hy : a.assigned q y) (hb : b.blocked q y) :
    ∃ j, a.loss b q j y := by
  obtain ⟨k, hu, t, ht⟩ := hb
  have hr : a.released q y t := (h _ _ _).mpr (Or.inr ⟨k, hu, ht⟩)
  obtain ⟨v, hv, hmin⟩ := wellFounded_lt.has_min {s | a.released q y s} ⟨t, hr⟩
  have hn : ∀ s, s < v → ¬ a.released q y s := fun s hs he => hmin s he hs
  rcases (h _ _ _).mp hv with ⟨_, hbad⟩ | ⟨j, hu', ht'⟩
  · exact (hbad hg).elim
  · refine ⟨j, (a.assigned_mem hy).1, hu', v, ⟨ht', ?_⟩, a.assigned_survives hy hn⟩
    exact fun s hs he => hn s hs ((h _ _ _).mpr (Or.inr ⟨j, hu', he⟩))

theorem loss_fits {I : Type*} {q : Q} (j : b.Slot q)
    (h : ∀ t, b.first q j t →
      Fits (fun y => (a.W q y ∧ b.U q j y) ∧ a.live t (a.side q) y) I) :
    Fits (a.loss b q j) I := by
  by_cases he : ∃ t, b.first q j t
  · obtain ⟨t, ht⟩ := he
    apply (h t ht).restrict
    rintro y ⟨hw, hu, s, hs, hl⟩
    exact ⟨⟨hw, hu⟩, b.first_unique hs ht ▸ hl⟩
  · have empty : ∀ y : Subtype (a.loss b q j), False := by
      rintro ⟨_, _, _, t, ht, _⟩
      exact he ⟨t, ht⟩
    exact ⟨fun y => (empty y).elim, fun y => (empty y).elim⟩

theorem batch_injection (q : Q)
    (hpool : ∀ p, a.request p = q → ¬ Fits (a.pool q) {r : P // r ≤ p}) :
    Fits (fun p => a.request p = q) (Subtype (a.assigned q)) := by
  let R := {p : P // a.request p = q}
  have fillPos (p : R) : ∃ y, a.assignment p.val = some y := by
    apply a.matched
    rw [p.property]
    exact hpool _ p.property
  let f (p : R) : Subtype (a.assigned q) :=
    ⟨(fillPos p).choose, p.val, p.property, (fillPos p).choose_spec⟩
  refine ⟨f, fun p r h => Subtype.ext ?_⟩
  have he : a.request p.val = a.request r.val := p.property.trans r.property.symm
  have hy : (fillPos p).choose = (fillPos r).choose := congrArg Subtype.val h
  exact a.unique_at_exposure (congrArg a.side he) (congrArg a.exposure he)
    (fillPos r).choose_spec ((fillPos p).choose_spec.trans (congrArg some hy))

theorem response_nonempty {I : Type*} (h : a.implements b) {q : Q} (hg : b.genuine q)
    (hpool : ∀ p, a.request p = q → ¬ Fits (a.pool q) {r : P // r ≤ p})
    (hsmall : ∀ j t, b.first q j t →
      Fits (fun y => (a.W q y ∧ b.U q j y) ∧ a.live t (a.side q) y) I)
    (hwidth : ¬ Fits (fun p => a.request p = q) (b.Slot q × I)) :
    ∃ y, a.response b q y := by
  by_contra hn
  have hcover (y : α) (hy : a.assigned q y) : ∃ j, a.loss b q j y := by
    apply a.blocked_mem_loss b h hg hy
    by_contra hb
    exact hn ⟨y, hy, hb⟩
  obtain ⟨f, hf⟩ := a.batch_injection q hpool
  obtain ⟨g, hg'⟩ := fits_of_union hcover (fun j => a.loss_fits b j (hsmall j))
  exact hwidth ⟨g ∘ f, hg'.comp hf⟩

end Plan

end

end OrdinalRecursion.Allocation
