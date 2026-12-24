module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RelativeBounds

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical.Routing

open scoped Computability Classical
open Nat

noncomputable section

variable {R A B Q : ℕ → Prop} {f g x y z : ℕ → ℕ}

variable (T : Tests B) (f : ℕ → ℕ)

variable {T f} (p : ∀ i, A i ↔ ∃ k, f (pair i k) = 0)
include p

theorem agreement {k}
    (q : ∀ x o, o = bit A x ↔ ∃ w, T.result (index k) x o w (piece T f (side k)))
    (x) : ∃ t, ∀ s ≥ t, agree T s (state T f s) k x := by
  obtain ⟨w,d⟩ := (q x _).mp rfl
  obtain ⟨t,e⟩ := stable T f (max w x+1)
  refine ⟨max w t, fun s hs => ?_⟩
  have v : bit (listed s (state T f s)) x = bit A x := by
    unfold bit
    rw [propext (show listed s (state T f s) x ↔ A x from correct p e (by omega) (by omega))]
  have u : side k ≠ 0 := by rcases side_cases k with h|h <;> omega
  have transfer (o j) (hj : j ≤ w) := T.localize (index k) x o j (part T f s (side k))
    (piece T f (side k)) fun _ hi => correct_part e (by omega) (by omega) u
  unfold agree
  rw [v]
  exact ⟨w, by omega, (transfer _ w le_rfl).mpr d, fun j hj o _ r =>
    (q x o).mpr ⟨_, (transfer _ j (by omega)).mp r⟩⟩

omit p in
theorem finite_stage {P : ℕ → ℕ → Prop} (a : ∀ i, ∃ t, ∀ s ≥ t, P i s) (n) :
    ∃ t, ∀ s ≥ t, ∀ i < n, P i s := by
  induction n with
  | zero => exact ⟨0, fun _ _ _ e => (not_lt_zero _ e).elim⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := a n
    refine ⟨max u v, fun s l i r => ?_⟩
    rcases eq_or_lt_of_le (le_of_lt_succ r) with rfl|h
    · exact hv s (by omega)
    · exact hu s (by omega) i h

theorem separates (T : Tests B) (a : Total B f) (h : ¬ oracle A ≤ᵀ oracle B)
    {i} (hi : i = 1 ∨ i = 2) : ¬ oracle A ≤ᵀ oracle (merge B (piece T f i)) := by
  intro u
  obtain ⟨e,q⟩ := T.universal _ _ u
  obtain ⟨k,l,y⟩ : ∃ k, side k = i ∧ index k = e := by
    rcases hi with rfl|rfl
    · exact ⟨pair 0 e, by simp [side, chooseNat], by simp [index]⟩
    · exact ⟨pair 1 e, by simp [side, chooseNat], by simp [index]⟩
  rw [← l, ← y] at q
  obtain ⟨t,b⟩ := all_settle p T a h k
  have constant (s) (r : s ≥ t) : record T f s k = record T f t k := by
    induction s, r using Nat.le_induction with
    | base => rfl
    | succ s r ih => rw [record_next, chooseNat, ite_eq_right (b s r), ih]
  obtain ⟨v,d⟩ := finite_stage (P := fun j s => agree T s (state T f s) k j)
    (agreement p q) (record T f t k + 1)
  let s := pair 1 (pair k (max v t))
  have g : max v t ≤ s := (right_le_pair ..).trans (right_le_pair ..)
  apply b s (by omega)
  refine ⟨by simp [s], by simp [s,target], ?_⟩
  change ∀ j < record T f s k + 1, _
  rw [constant s (by omega)]
  exact d s (by omega)

end
end OrdinalRecursion.Splitting.Numerical.Routing
