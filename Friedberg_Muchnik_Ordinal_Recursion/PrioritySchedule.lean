module

public import Friedberg_Muchnik_Ordinal_Recursion.PriorityCore

namespace OrdinalRecursion.Priority

@[expose] public section

universe u

variable {κ : Type u}

structure Clock (κ : Type u) where
  zero : κ
  one : κ
  pair : κ → κ → κ

namespace Clock

variable [LinearOrder κ] (C : Clock κ)

structure Laws : Prop where
  well_order : WellFounded ((· < ·) : κ → κ → Prop)
  later : ∀ n : κ, ∃ u, n < u
  zero_one : C.zero < C.one
  least_positive : ∀ v, C.zero < v → C.one ≤ v
  onto : ∀ t, ∃ a b, t = C.pair a b
  precedes : ∀ a b x y, C.pair a b < C.pair x y ↔
    max a b < max x y ∨ (max a b = max x y ∧ (a < x ∨ (a = x ∧ b < y)))

def Slots (key n m : κ) : Prop :=
  ∃ u, C.zero < C.pair key u ∧ n = C.pair (C.pair key u) C.zero ∧
    m = C.pair (C.pair key u) C.one

variable {C}

theorem Laws.bound (h : C.Laws) (x y : κ) : max x y ≤ C.pair x y := by
  suffices H : ∀ m a b, max a b = m → m ≤ C.pair a b from H _ x y rfl
  intro m
  induction m using h.well_order.induction with
  | h m ih =>
    intro a b he
    apply le_of_not_gt
    intro hlt
    let p := C.pair a b
    have hp : p ≤ C.pair p p := ih p hlt p p (max_self p)
    have hl : C.pair p p < C.pair a b := by
      apply (h.precedes _ _ _ _).mpr
      left
      rw [max_self, he]
      exact hlt
    exact (not_lt_of_ge hp) hl

theorem Laws.first (h : C.Laws) (x y : κ) : x ≤ C.pair x y :=
  le_trans (le_max_left _ _) (h.bound x y)

theorem Laws.second (h : C.Laws) (x y : κ) : y ≤ C.pair x y :=
  le_trans (le_max_right _ _) (h.bound x y)

theorem Laws.next (h : C.Laws) (v : κ) (hv : C.zero < v) :
    C.pair v C.zero < C.pair v C.one ∧
    ∀ t, C.pair v C.zero < t → C.pair v C.one ≤ t := by
  have hz := max_eq_left hv.le
  have ho := max_eq_left (h.least_positive v hv)
  constructor
  · exact (h.precedes _ _ _ _).mpr (Or.inr ⟨hz.trans ho.symm, Or.inr ⟨rfl, h.zero_one⟩⟩)
  intro t ht
  obtain ⟨a, b, rfl⟩ := h.onto t
  apply le_of_not_gt
  intro hl
  rw [h.precedes, hz] at ht
  rw [h.precedes, ho] at hl
  rcases ht with hm | ⟨he, ha⟩
  · rcases hl with hm' | ⟨he', _⟩
    · exact (lt_asymm hm hm')
    · exact hm.ne he'.symm
  rcases hl with hm' | ⟨_, ha'⟩
  · exact hm'.ne he.symm
  rcases ha with hav | ⟨hav, hzb⟩
  · rcases ha' with hav' | ⟨hav', _⟩
    · exact lt_asymm hav hav'
    · exact hav.ne hav'.symm
  rcases ha' with hav' | ⟨_, hbo⟩
  · exact hav'.ne hav.symm
  · exact (not_lt_of_ge (h.least_positive b hzb)) hbo

theorem Laws.recur (h : C.Laws) (key cut : κ) :
    ∃ n m, cut ≤ n ∧ C.Slots key n m := by
  obtain ⟨u, hu⟩ := h.later (max cut C.zero)
  have hz := lt_of_le_of_lt (le_max_right cut C.zero) hu
  have hv := lt_of_lt_of_le hz (h.second key u)
  have hn := le_trans (le_max_left cut C.zero) hu.le
  exact ⟨_, _, le_trans (le_trans hn (h.second key u)) (h.first _ C.zero), u, hv, rfl, rfl⟩

theorem Slots.consecutive {key n m : κ} (hs : C.Slots key n m) (h : C.Laws) :
    n < m ∧ ∀ t, n < t → m ≤ t := by
  obtain ⟨u, hv, rfl, rfl⟩ := hs
  exact h.next _ hv

end Clock

section Groups

variable [LinearOrder κ]

def Higher (finish : κ → κ → κ → Prop) (k t : κ) : Prop :=
  ∃ j a, j < k ∧ finish j a t

structure GroupCollection (finish : κ → κ → κ → Prop) (k : κ) : Prop where
  late_labels : ∀ j, j < k → ∃ n u, ∀ a t, n ≤ t → finish j a t → a ≤ u
  partial_bounds : ∀ j, j < k → ∀ n u,
    (∀ a, a ≤ u → ∀ s t, n ≤ s → n ≤ t →
      finish j a s → finish j a t → s = t) →
    ∃ cut, ∀ a, a ≤ u → ∀ t, cut ≤ t → ¬ finish j a t
  preceding_bounds : ∀ j, j ≤ k →
    (∀ v, v < j → ∃ n, ∀ a t, n ≤ t → ¬ finish v a t) →
    ∃ n, ∀ t, n ≤ t → ¬ Higher finish j t

theorem group_bounds {finish : κ → κ → κ → Prop} {k : κ}
    (wf : WellFounded ((· < ·) : κ → κ → Prop)) (hc : GroupCollection finish k)
    (injure : ∀ j a s t, s < t → finish j a s → finish j a t →
      ∃ v, s < v ∧ v < t ∧ Higher finish j v) :
    ∃ n, ∀ t, n ≤ t → ¬ Higher finish k t := by
  apply hc.preceding_bounds k le_rfl
  intro j
  induction j using wf.induction with
  | h j ih =>
    intro hj
    obtain ⟨n, hn⟩ := hc.preceding_bounds j hj.le
      (fun v hv => ih v hv (lt_trans hv hj))
    obtain ⟨l, u, hl⟩ := hc.late_labels j hj
    have no_pair : ∀ a s t, n ≤ s → s < t → finish j a s → finish j a t → False := by
      intro a s t hns hst hs ht
      obtain ⟨v, hsv, _, hv⟩ := injure j a s t hst hs ht
      exact hn v (le_trans hns hsv.le) hv
    have single : ∀ a, a ≤ u → ∀ s t, n ≤ s → n ≤ t →
        finish j a s → finish j a t → s = t := by
      intro a _ s t hns hnt hs ht
      rcases lt_trichotomy s t with hlt | he | hgt
      · exact (no_pair a s t hns hlt hs ht).elim
      · exact he
      · exact (no_pair a t s hnt hgt ht hs).elim
    obtain ⟨cut, hcut⟩ := hc.partial_bounds j hj n u single
    refine ⟨max l cut, ?_⟩
    intro a t hlate ht
    exact hcut a (hl a t (le_trans (le_max_left l cut) hlate) ht)
      t (le_trans (le_max_right l cut) hlate) ht

end Groups

end

end OrdinalRecursion.Priority
