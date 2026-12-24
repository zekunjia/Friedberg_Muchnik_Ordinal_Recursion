module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RelativeProtection
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RelativeEffectivity

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical.Routing

open scoped Computability Classical
open Nat

noncomputable section

variable {R A B Q : ℕ → Prop} {f g x y z : ℕ → ℕ}

variable (T : Tests B) (f : ℕ → ℕ)

def settles (k : ℕ) := ∃ t, ∀ s ≥ t, ¬ acts T f s k

theorem record_mono (k : ℕ) {s t} (l : s ≤ t) : record T f s k ≤ record T f t k := by
  induction t, l using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    rw [record_next, chooseNat]
    split <;> omega

variable {T f} {k t : ℕ}

theorem covers_late (d : ¬ settles T f k) (x t : ℕ) :
    ∃ s ≥ t, acts T f s k ∧ x ≤ record T f s k := by
  unfold settles at d
  push Not at d
  induction x with
  | zero => obtain ⟨s, h, u⟩ := d t; exact ⟨s,h,u,Nat.zero_le _⟩
  | succ x ih =>
    obtain ⟨s, h, u, a⟩ := ih
    obtain ⟨r, e, v⟩ := d (s+1)
    have g := record_mono T f k e
    rw [record_next, chooseNat, ite_eq_left u] at g
    exact ⟨r, by omega, v, by omega⟩

def witnessed (T : Tests B) (f : ℕ → ℕ) (t k x s : ℕ) :=
  ¬ s < t ∧ acts T f s k ∧ x < record T f s k + 1

theorem witnessed_dec (T : Tests B) (a : Total B f) (t k : ℕ) :
    Dec B (fun n => witnessed T f t k (unpair n).1 (unpair n).2) :=
  (before Total.right (Total.const t)).neg.conj
    ((extend_dec T Total.right ((state_total T a).comp Total.right) (Total.const k)).conj
      (before Total.left ((length_total Total.right ((state_total T a).comp Total.right)
        (Total.const k)).sum (Total.const 1))))

variable (p : ∀ i, A i ↔ ∃ k, f (pair i k) = 0)
include p

theorem settles_of_earlier (a : Total B f) (h : ¬ oracle A ≤ᵀ oracle B)
    {m} (b : earlier T f k m) : settles T f k := by
  by_contra n
  obtain ⟨t, e⟩ := stable T f m
  have bit_eq (i s) (w : witnessed T f t k i s) : present T f s i ↔ A i := by
    obtain ⟨u,g⟩ := stable T f (i+1)
    obtain ⟨v,l,r,j⟩ := covers_late n i (max s u)
    have y := consistent b e (not_lt.mp w.1) w.2.1 (by omega) r
      (le_of_lt_succ w.2.2) j
    rw [← bit_zero (A := present T f s) (i := i), y, bit_zero]
    exact correct p g (by omega) (by omega)
  have has (i) : ∃ s, witnessed T f t k i s := by
    obtain ⟨s,l,u,y⟩ := covers_late n i t
    exact ⟨s,not_lt.mpr l,u, by omega⟩
  have c := witnessed_dec T a t k
  have d := listed_dec Total.right ((state_total T a).comp Total.right) Total.left
  apply h
  apply Semi.decide
  · apply semi_search (p := fun i s => witnessed T f t k i s ∧ present T f s i) (c.conj d)
    exact fun i => ⟨fun hi => ⟨_, (has i).choose_spec, (bit_eq i _ (has i).choose_spec).mpr hi⟩,
      fun ⟨s,w,x⟩ => (bit_eq i s w).mp x⟩
  · apply semi_search (p := fun i s => witnessed T f t k i s ∧ ¬ present T f s i) (c.conj d.neg)
    exact fun i => ⟨fun hi => ⟨_, (has i).choose_spec, (bit_eq i _ (has i).choose_spec).not.mpr hi⟩,
      fun ⟨s,w,x⟩ => (bit_eq i s w).not.mp x⟩

theorem all_settle (T : Tests B) (a : Total B f) (h : ¬ oracle A ≤ᵀ oracle B)
    (k : ℕ) : settles T f k := by
  suffices q : ∃ m, earlier T f k m from settles_of_earlier p a h q.choose_spec
  induction k with
  | zero => exact ⟨0, fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ k ih =>
    obtain ⟨m,b⟩ := ih
    obtain ⟨t,g⟩ := settles_of_earlier p a h b
    refine ⟨max m t, fun j hj u => ?_⟩
    rcases eq_or_lt_of_le (le_of_lt_succ hj) with rfl | r
    · suffices bound T f u j ≤ t by omega
      induction u with
      | zero => exact le_trans (bound_le T f 0 j) (Nat.zero_le t)
      | succ u ih =>
        rw [bound_next, chooseNat]
        split
        · next v => exact Nat.lt_of_not_ge fun l => g u l v
        · exact ih
    · exact le_trans (b j r u) (le_max_left ..)

end
end OrdinalRecursion.Splitting.Numerical.Routing
