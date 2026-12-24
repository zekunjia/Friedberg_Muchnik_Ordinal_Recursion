module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RelativeEntries

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical.Routing

open scoped Computability Classical
open Nat

noncomputable section

variable {R A B Q : ℕ → Prop} {f g x y z : ℕ → ℕ}

variable (T : Tests B) (f : ℕ → ℕ)

theorem bound_next (s k : ℕ) :
    bound T f (s+1) k = chooseNat (acts T f s k) (s+1) (bound T f s k) := by
  unfold bound restraint
  rw [read_next, cell, unpair_pair]
  change (unpair (chooseNat (acts T f s k) (pair (record T f s k + 1) (s+1))
    (unpair (read s (state T f s) k)).2)).2 = _
  unfold chooseNat
  split <;> simp

theorem record_next (s k : ℕ) :
    record T f (s+1) k = chooseNat (acts T f s k) (record T f s k + 1) (record T f s k) := by
  unfold record lengthAt
  rw [read_next, cell, unpair_pair]
  change (unpair (chooseNat (acts T f s k) (pair (record T f s k + 1) (s+1))
    (unpair (read s (state T f s) k)).2)).1 = _
  unfold chooseNat
  split <;> simp
  rfl

theorem bound_le (s k : ℕ) : bound T f s k ≤ s := by
  induction s with
  | zero => simp [bound, restraint, read]
  | succ s ih =>
    rw [bound_next, chooseNat]
    split <;> omega

theorem bound_mono (k : ℕ) {s t} (l : s ≤ t) : bound T f s k ≤ bound T f t k := by
  induction t, l using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    rw [bound_next, chooseNat]
    have := bound_le T f t k
    split <;> omega

theorem protects_first {s c k i} (b : i < restraint s c k) (m : k < s)
    (a : ∀ j < k, ¬ i < restraint s c j) : assigned s c i ≠ side k := by
  unfold assigned chooseNat
  split
  · next h =>
    obtain ⟨j, _, q, h, z⟩ := h
    rcases lt_trichotomy j k with l|l|l
    · exact (a _ l q).elim
    · subst j; omega
    · exact (z _ l b).elim
  · next h =>
    exact fun e => h ⟨k,m,b,e.symm,a⟩

variable {T f} {s t m k : ℕ}

def earlier (T : Tests B) (f : ℕ → ℕ) (k m : ℕ) :=
  ∀ j < k, ∀ u, bound T f u j ≤ m

theorem preserved (a : earlier T f k m)
    (b : ∀ u ≥ t, ∀ i < m, label T f u i = label T f t i)
    (l : s ≥ t) (v : acts T f s k) {i} (r : i ≤ s) (u : ℕ) (d : s ≤ u) :
    part T f s (side k) i ↔ part T f u (side k) i := by
  induction u, d using Nat.le_induction with
  | base => rfl
  | succ u h ih =>
    rw [ih]
    change label T f u i = side k ↔ label T f (u+1) i = side k
    by_cases z : label T f (u+1) i = label T f u i
    · rw [z]
    obtain ⟨e, w⟩ := changes T f z
    have ne : u ≠ s := fun hu => v.1 (hu ▸ e.1)
    have g : i < bound T f u k := by
      have j := bound_mono T f k (show s+1 ≤ u by omega)
      rw [bound_next, chooseNat, ite_eq_left v] at j
      omega

    have small : m ≤ i := by
      by_contra! hi
      exact z ((b _ (by omega) i hi).trans (b _ (by omega) i hi).symm)
    have ku : k < u := by rw [v.2.1]; have := target_le s; omega
    have p := protects_first (s := u) (c := state T f u) g ku
      (fun j hj => not_lt_of_ge (le_trans (a j hj u) small))
    have q : label T f u i = 0 := e.2.2.2
    rw [q, w, iff_false_intro p]
    rcases side_cases k with h|h <;> simp [h]

theorem bit_lt (A : ℕ → Prop) (x) : bit A x < 2 := by unfold bit; split <;> decide

theorem consistent (a : earlier T f k m)
    (b : ∀ u ≥ t, ∀ i < m, label T f u i = label T f t i)
    (l : s ≥ t) (v : acts T f s k) {u} (d : s ≤ u) (y : acts T f u k)
    {x} (r : x ≤ record T f s k) (m' : x ≤ record T f u k) :
    bit (present T f s) x = bit (present T f u) x := by
  obtain ⟨w, h, q, n⟩ := v.2.2 x (succ_le_succ r)
  obtain ⟨w', _, q', n'⟩ := y.2.2 x (succ_le_succ m')
  have transfer (o j) (hj : j ≤ w) := T.localize (index k) x o j (part T f s (side k))
    (part T f u (side k)) fun _ hi => preserved a b l v (by omega) u d
  rcases le_total w w' with e|e
  · exact n' w (by omega) _ (bit_lt ..) ((transfer _ w le_rfl).mp q)
  · exact (n w' (by omega) _ (bit_lt ..) ((transfer _ w' e).mpr q')).symm

end
end OrdinalRecursion.Splitting.Numerical.Routing
