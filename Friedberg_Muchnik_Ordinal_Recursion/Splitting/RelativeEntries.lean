module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RelativeStages

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical.Routing

open scoped Computability Classical
open Nat

noncomputable section

variable {R A B Q : ℕ → Prop} {f g x y z : ℕ → ℕ}

variable (T : Tests B) (f : ℕ → ℕ)

def label (s : ℕ) := owner s (state T f s)
def present (s : ℕ) := listed s (state T f s)
def part (s a : ℕ) := portion s (state T f s) a
def record (s : ℕ) := lengthAt s (state T f s)
def bound (s : ℕ) := restraint s (state T f s)
def acts (s : ℕ) := extend T s (state T f s)
def piece (a i : ℕ) := ∃ s, part T f s a i

theorem label_next (s i : ℕ) : label T f (s+1) i =
    chooseNat (enter f s (state T f s) i) (assigned s (state T f s) i) (label T f s i) := by
  unfold label owner
  rw [read_next, cell, unpair_pair]
  rfl

theorem changes {s i} (e : label T f (s+1) i ≠ label T f s i) :
    enter f s (state T f s) i ∧ label T f (s+1) i = assigned s (state T f s) i := by
  rw [label_next, chooseNat] at *
  split at e
  · next u => exact ⟨u, ite_eq_left u⟩
  · exact (e rfl).elim

theorem permanent {s t i} (a : s ≤ t) (v : present T f s i) :
    label T f t i = label T f s i := by
  induction t, a using Nat.le_induction with
  | base => rfl
  | succ t _ ih =>
    rw [label_next, chooseNat, ite_eq_right, ih]
    intro e
    exact v (ih.symm.trans e.2.2.2)

theorem label_zero (i) : label T f 0 i = 0 := by simp [label, owner, read]

theorem assigned_cases (s c i) : assigned s c i = 1 ∨ assigned s c i = 2 := by
  unfold assigned chooseNat
  split <;> simp

theorem entered {s i} (a : present T f s i) :
    (∃ k, f (pair i k) = 0) ∧ (label T f s i = 1 ∨ label T f s i = 2) := by
  induction s with
  | zero => exact (a (label_zero T f i)).elim
  | succ s ih =>
    by_cases h : label T f (s+1) i = label T f s i
    · rw [h]
      exact ih (fun b => a (h.trans b))
    obtain ⟨v, w⟩ := changes T f h
    rw [w]
    refine ⟨⟨(unpair (unpair s).2).2, ?_⟩, assigned_cases ..⟩
    rw [v.2.2.1, target, pair_unpair]
    exact v.2.1

theorem appears {i k} (a : f (pair i k) = 0) : ∃ s, present T f s i := by
  let s := pair 0 (pair i k)
  by_cases b : present T f s i
  · exact ⟨_, b⟩
  have n : owner s (state T f s) i = 0 := by_contra b
  have e : enter f s (state T f s) i := by simp [enter, n, s, target, a] at *
  refine ⟨s+1, ?_⟩
  change label T f (s+1) i ≠ 0
  rw [label_next, chooseNat, ite_eq_left e]
  rcases assigned_cases s (state T f s) i with h|h <;> omega

theorem stable (m : ℕ) : ∃ t, ∀ s ≥ t, ∀ i < m, label T f s i = label T f t i := by
  induction m with
  | zero => exact ⟨0, fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    obtain ⟨t, h⟩ := ih
    obtain ⟨u, b⟩ : ∃ u, ∀ s ≥ u, label T f s m = label T f u m := by
      by_cases e : ∃ s, present T f s m
      · exact ⟨_, fun _ l => permanent T f l e.choose_spec⟩
      · have g (s) : label T f s m = 0 := by_contra fun n => e ⟨s,n⟩
        exact ⟨0, fun s _ => (g s).trans (g 0).symm⟩
    refine ⟨max t u, fun s hs i hi => ?_⟩
    rcases eq_or_lt_of_le (le_of_lt_succ hi) with rfl | v
    · exact (b s (by omega)).trans (b _ (by omega)).symm
    · exact (h s (by omega) i v).trans (h _ (by omega) i v).symm

variable {T f} (p : ∀ i, A i ↔ ∃ k, f (pair i k) = 0)
include p

theorem cover (i) : A i ↔ piece T f 1 i ∨ piece T f 2 i := by
  rw [p]
  constructor
  · intro h
    obtain ⟨s, e⟩ := appears T f h.choose_spec
    exact (entered T f e).2.imp (fun v => ⟨s,v⟩) (fun v => ⟨s,v⟩)
  · rintro (⟨s,h⟩ | ⟨s,h⟩) <;>
      exact (entered T f (s := s) (i := i) (by change label T f s i ≠ 0; rw [show label T f s i = _ from h]; decide)).1

theorem correct {t m} (b : ∀ s ≥ t, ∀ i < m, label T f s i = label T f t i)
    {s i} (l : t ≤ s) (r : i < m) : present T f s i ↔ A i := by
  rw [p]
  refine ⟨fun h => (entered T f h).1, ?_⟩
  rintro ⟨k, v⟩
  obtain ⟨u, w⟩ := appears T f v
  intro h
  exact w ((permanent T f (le_max_left u s) w).symm.trans
    ((b _ (by omega) _ r).trans ((b s l i r).symm.trans h)))

omit p in
theorem correct_part {t m} (b : ∀ s ≥ t, ∀ i < m, label T f s i = label T f t i)
    {s i} (l : t ≤ s) (r : i < m) {a : ℕ} (n : a ≠ 0) :
    part T f s a i ↔ piece T f a i := by
  refine ⟨fun h => ⟨s,h⟩, ?_⟩
  rintro ⟨u, w⟩
  exact (b s l i r).trans ((b (max u s) (by omega) i r).symm.trans
    ((permanent T f (le_max_left u s) (i := i) (fun e => n (Eq.trans (Eq.symm w) e))).trans w))

end
end OrdinalRecursion.Splitting.Numerical.Routing
