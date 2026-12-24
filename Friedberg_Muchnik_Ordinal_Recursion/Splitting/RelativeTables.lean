module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RelativeComputations

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical.Routing

open scoped Computability Classical
open Nat

noncomputable section

variable {R A B Q : ℕ → Prop} {f g x y z : ℕ → ℕ}

def table (n : ℕ) (F : ℕ → ℕ) : ℕ := Nat.rec 0 (fun j z => pair (F j) z) n

def trim (c k : ℕ) : ℕ := Nat.rec c (fun _ z => (unpair z).2) k

def read (n c i : ℕ) : ℕ :=
  if i < n then (unpair (trim c (n - (i + 1)))).1 else 0

theorem trim_pair (x c k) : trim (pair x c) (k+1) = trim c k := by
  induction k with
  | zero => simp [trim]
  | succ k ih => exact congrArg (fun z => (unpair z).2) ih

theorem read_table {n i : ℕ} (F : ℕ → ℕ) (a : i < n) : read n (table n F) i = F i := by
  unfold read
  rw [ite_eq_left a]
  induction n with
  | zero => omega
  | succ n ih =>
    change (unpair (trim (pair (F n) (table n F)) _)).1 = _
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ a) with e | l
    · subst i
      simp [trim]
    · rw [show n + 1 - (i + 1) = (n - (i+1)) + 1 by omega, trim_pair]
      exact ih l

theorem table_total {F : ℕ → ℕ → ℕ} (n : Total B f)
    (b : Total B (fun i => F (unpair i).1 (unpair i).2)) :
    Total B (fun i => table (f i) (F i)) := by
  apply loop (L := fun i j z => pair (F i j) z) (Total.const 0) n
  simpa only [unpair_pair] using
    (b.comp (Total.left.pair (Total.left.comp Total.right))).pair (Total.right.comp Total.right)

theorem read_total (a : Total B f) (b : Total B g) (c : Total B x) :
    Total B (fun i => read (f i) (g i) (x i)) := by
  unfold read trim
  convert (before c a).branch
    (Total.left.comp (loop (L := fun _ _ z => (unpair z).2)
      b (diff a (c.sum (Total.const 1))) (Total.right.comp (Total.right.comp Total.right))))
    (Total.const 0) using 1
  funext i
  split <;> simp_all

structure Tests (B : ℕ → Prop) where
  result : ℕ → ℕ → ℕ → ℕ → (ℕ → Prop) → Prop
  localize : ∀ e x o w P Q, (∀ i ≤ w, P i ↔ Q i) → (result e x o w P ↔ result e x o w Q)
  compute : ∀ {e x o w : ℕ → ℕ} {P : ℕ → ℕ → Prop}, Total B e → Total B x →
    Total B o → Total B w →
    (∀ {n j}, Total B n → Total B j → Dec B (fun i => P (n i) (j i))) →
    Dec B (fun i => result (e i) (x i) (o i) (w i) (P i))
  universal : ∀ A P, oracle A ≤ᵀ oracle (merge B P) →
    ∃ e, ∀ x o, o = bit A x ↔ ∃ w, result e x o w P

theorem semi_search {p : ℕ → ℕ → Prop} (a : Dec B (fun n => p (unpair n).1 (unpair n).2))
    (e : ∀ i, A i ↔ ∃ j, p i j) : Semi B A := by
  exact ⟨_, a.val, fun i => by simp only [bit_zero, unpair_pair, e i]⟩

end
end OrdinalRecursion.Splitting.Numerical.Routing
