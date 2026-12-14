module

public import Friedberg_Muchnik_Ordinal_Recursion.AllocationRelease
public import Mathlib.SetTheory.Cardinal.SchroederBernstein

namespace OrdinalRecursion.Allocation

@[expose] public section

universe u v w x z

variable {α : Type u} {T : Type v} {Q : Type w} {P : Type x} {R : Type z}

def Contains (X : α → Prop) (K : Type*) : Prop := Nonempty (K ↪ Subtype X)

theorem Contains.mono {X Y : α → Prop} {K : Type*} (h : Contains X K)
    (hsub : ∀ y, X y → Y y) : Contains Y K := by
  obtain ⟨f⟩ := h
  refine ⟨⟨fun i => ⟨(f i).val, hsub _ (f i).property⟩, ?_⟩⟩
  exact fun _ _ he => f.injective (Subtype.ext (congrArg (fun y : Subtype Y => y.val) he))

theorem exists_large_row {X : α → Prop} {K : Type*} (row : α → R)
    (h : ¬ Fits X (R × K)) : ∃ r, Contains (fun y => X y ∧ row y = r) K := by
  by_contra hn
  let Y (r : R) (y : α) := X y ∧ row y = r
  apply h
  refine fits_of_union (Y := Y) (fun y hy => ⟨row y, hy, rfl⟩) ?_
  intro r
  rcases Function.Embedding.total (Subtype (Y r)) K with hF | hf
  · obtain ⟨f⟩ := hF
    exact ⟨f, f.injective⟩
  · exact (hn ⟨r, hf⟩).elim

def rowSection [LT R] (W : Q → α → Prop) (row : α → R) (χ : Q → Type*)
    (wide : Q → (α → Prop) → Prop) (q : Q) (L : α → Prop) (y : α) : Prop :=
  wide q (fun x => W q x ∧ L x) ∧
  Contains (fun x => (W q x ∧ L x) ∧ row x = row y) (χ q) ∧
  ∀ r, r < row y → ¬ Contains (fun x => (W q x ∧ L x) ∧ row x = r) (χ q)

def fullSection (W : Q → α → Prop) (χ : Q → Type*) (q : Q) (L : α → Prop) (_ : α) : Prop :=
  Contains (fun x => W q x ∧ L x) (χ q)

def failureTest (W : Q → α → Prop) (b : Program α T Q)
    (size : Q → (α → Prop) → Prop) (q : Q) (j : b.Slot q) (_ : T) (L : α → Prop) : Prop :=
  ¬ size q (fun x => (W q x ∧ b.U q j x) ∧ L x)

namespace Plan

variable [LinearOrder T] [LinearOrder P] [WellFoundedLT P] [WellFoundedLT T]
  (a : Plan α T Q P) (b : Program α T Q)

def atExposure (q : Q) (y : α) : Prop :=
  a.W q y ∧ a.live (a.exposure q) (a.side q) y

def Large (size : Q → (α → Prop) → Prop) (q : Q) (X : α → Prop) : Prop :=
  ∀ t, size q (fun y => X y ∧ a.live t (a.side q) y)

theorem large_mono {size : Q → (α → Prop) → Prop} {q : Q} {X Y : α → Prop}
    (hmono : ∀ X Y, (∀ y, X y → Y y) → size q X → size q Y)
    (h : a.Large size q X) (hsub : ∀ y, X y → Y y) : a.Large size q Y :=
  fun t => hmono _ _ (fun _ hy => ⟨hsub _ hy.1, hy.2⟩) (h t)

theorem large_of_layers {χ : Q → Type*} {q : Q} {X : α → Prop}
    (h : ∀ t, Contains (fun y => X y ∧ a.D y ∧ t ≤ a.layer y) (χ q)) :
    a.Large (fun q Z => Contains Z (χ q)) q X :=
  fun t => (h t).mono (fun _ hy => ⟨hy.1, a.live_of_layer hy.2.1 _ hy.2.2⟩)

theorem avoids_failure {size : Q → (α → Prop) → Prop} {q : Q} {j : b.Slot q}
    (h : ¬ a.Large size q (fun y => a.W q y ∧ b.U q j y)) {y : α}
    (hy : a.response (a.evaluated b (failureTest a.W b size)) q y) : ¬ b.U q j y := by
  intro hu
  apply h
  intro t
  by_contra hf
  exact hy.2 ⟨j, hu, t, hf⟩

def Legal (q : Q) (I : Type*) : Prop :=
  (∀ j t, b.first q j t →
    Fits (fun y => (a.W q y ∧ b.U q j y) ∧ a.live t (a.side q) y) I) ∧
  ¬ Fits (fun p => a.request p = q) (b.Slot q × I)

def RankBound (q : Q) (K : Type*) : Prop :=
  ∀ p, a.request p = q → ¬ Nonempty (K ↪ {r : P // r ≤ p})

omit [WellFoundedLT P] [WellFoundedLT T] [LinearOrder T] in
theorem rank_bound_excludes_fit {q : Q} {K : Type*} (h : a.RankBound q K)
    {X : α → Prop} (hx : Contains X K) (p : P) (hp : a.request p = q) :
    ¬ Fits X {r : P // r ≤ p} := by
  obtain ⟨f⟩ := hx
  rintro ⟨g, hg⟩
  exact h p hp ⟨f.trans ⟨g, hg⟩⟩

theorem row_pool [LinearOrder R] [WellFoundedLT R] {row : α → R}
    {χ : Q → Type*} {wide : Q → (α → Prop) → Prop}
    (hs : a.sectionOf = rowSection a.W row χ wide) {q : Q}
    (hw : wide q (a.atExposure q)) (hrows : ¬ Fits (a.atExposure q) (R × χ q)) :
    Contains (a.pool q) (χ q) := by
  let good (r : R) := Contains (fun y => a.atExposure q y ∧ row y = r) (χ q)
  obtain ⟨r, hr, hmin⟩ := wellFounded_lt.has_min {s | good s} (exists_large_row row hrows)
  apply Contains.mono (show good r from hr)
  intro y hy
  refine ⟨hy.1.1, hy.1.2, ?_⟩
  rw [hs]
  unfold rowSection
  rw [hy.2]
  exact ⟨hw, hr, fun s ht he => hmin s he ht⟩

theorem row_assignment_unique [LinearOrder R] {row : α → R}
    {χ : Q → Type*} {wide : Q → (α → Prop) → Prop}
    (hs : a.sectionOf = rowSection a.W row χ wide) {q : Q} {y z : α}
    (hy : a.assigned q y) (hz : a.assigned q z) : row y = row z := by
  have hf := (a.assigned_mem hy).2.2
  have hg := (a.assigned_mem hz).2.2
  rw [hs] at hf hg
  exact le_antisymm (le_of_not_gt fun h => hf.2.2 _ h hg.2.1)
    (le_of_not_gt fun h => hg.2.2 _ h hf.2.1)

theorem row_response_iff [LinearOrder R] [WellFoundedLT R] {row : α → R}
    {χ : Q → Type*} {wide : Q → (α → Prop) → Prop} {I : Type*}
    (h : a.implements b) {q : Q} (hg : b.genuine q)
    (hs : a.sectionOf = rowSection a.W row χ wide)
    (hr : a.RankBound q (χ q)) (hl : a.Legal b q I)
    (hrows : wide q (a.atExposure q) → ¬ Fits (a.atExposure q) (R × χ q)) :
    (∃ y, a.response b q y) ↔ wide q (a.atExposure q) := by
  constructor
  · rintro ⟨_, hy⟩
    have ht := (a.assigned_mem hy.1).2.2
    rw [hs] at ht
    exact ht.1
  · intro hw
    exact a.response_nonempty b h hg
      (a.rank_bound_excludes_fit hr (a.row_pool hs hw (hrows hw))) hl.1 hl.2

theorem full_pool {χ : Q → Type*} (hs : a.sectionOf = fullSection a.W χ)
    {q : Q} (hw : Contains (a.atExposure q) (χ q)) : Contains (a.pool q) (χ q) := by
  apply hw.mono
  intro y hy
  refine ⟨hy.1, hy.2, ?_⟩
  rw [hs]
  exact hw

theorem full_response_iff {χ : Q → Type*} {I : Type*} (h : a.implements b)
    {q : Q} (hg : b.genuine q) (hs : a.sectionOf = fullSection a.W χ)
    (hr : a.RankBound q (χ q)) (hl : a.Legal b q I) :
    (∃ y, a.response b q y) ↔ Contains (a.atExposure q) (χ q) := by
  constructor
  · rintro ⟨_, hy⟩
    have ht := (a.assigned_mem hy.1).2.2
    rw [hs] at ht
    exact ht
  · intro hw
    exact a.response_nonempty b h hg
      (a.rank_bound_excludes_fit hr (a.full_pool hs hw)) hl.1 hl.2

end Plan

end

end OrdinalRecursion.Allocation
