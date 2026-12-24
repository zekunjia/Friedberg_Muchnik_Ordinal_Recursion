module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RelativeTables

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical.Routing

open scoped Computability Classical
open Nat

noncomputable section

variable {R A B Q : ℕ → Prop} {f g x y z : ℕ → ℕ}

def chooseNat (p : Prop) (a b : ℕ) := if p then a else b

theorem choose_total (u : Dec B A) (a : Total B f) (b : Total B g) :
    Total B (fun i => chooseNat (A i) (f i) (g i)) := u.branch a b

def side (k : ℕ) := chooseNat ((unpair k).1 = 0) 1 2
def index (k : ℕ) := (unpair k).2
def target (s : ℕ) := (unpair (unpair s).2).1

def owner (s c i : ℕ) := (unpair (read s c i)).1
def lengthAt (s c i : ℕ) := (unpair (unpair (read s c i)).2).1
def restraint (s c i : ℕ) := (unpair (unpair (read s c i)).2).2
def portion (s c a i : ℕ) := owner s c i = a
def listed (s c i : ℕ) := owner s c i ≠ 0

def protect (s c i : ℕ) : Prop :=
  ∃ k < s, i < restraint s c k ∧ side k = 1 ∧ ∀ j < k, ¬ i < restraint s c j

def assigned (s c i : ℕ) := chooseNat (protect s c i) 2 1

def enter (f : ℕ → ℕ) (s c i : ℕ) :=
  (unpair s).1 = 0 ∧ f (unpair s).2 = 0 ∧ i = target s ∧ owner s c i = 0

variable (T : Tests B)

def agree (s c k x : ℕ) : Prop :=
  ∃ w < s + 1, T.result (index k) x (bit (listed s c) x) w (portion s c (side k)) ∧
    ∀ v < w + 1, ∀ o < 2, T.result (index k) x o v (portion s c (side k)) →
      o = bit (listed s c) x

def extend (s c k : ℕ) :=
  (unpair s).1 ≠ 0 ∧ k = target s ∧ ∀ i < lengthAt s c k + 1, agree T s c k i

def cell (f : ℕ → ℕ) (s c i : ℕ) :=
  pair (chooseNat (enter f s c i) (assigned s c i) (owner s c i))
    (chooseNat (extend T s c i) (pair (lengthAt s c i + 1) (s+1)) (unpair (read s c i)).2)

def state (f : ℕ → ℕ) (s : ℕ) : ℕ :=
  Nat.rec 0 (fun t c => table (t+1) (cell T f t c)) s

theorem target_le (s : ℕ) : target s ≤ s :=
  le_trans (unpair_left_le _) (unpair_right_le _)

theorem side_cases (k : ℕ) : side k = 1 ∨ side k = 2 := by
  unfold side chooseNat
  split <;> simp

theorem read_next (f : ℕ → ℕ) (s i : ℕ) :
    read (s+1) (state T f (s+1)) i = cell T f s (state T f s) i := by
  by_cases l : i < s+1
  · exact read_table _ l
  have ne : i ≠ target s := by have := target_le s; omega
  have h : ¬ i < s := by omega
  simp [cell, enter, extend, ne, owner, read, l, h, chooseNat]
  rfl

end
end OrdinalRecursion.Splitting.Numerical.Routing
