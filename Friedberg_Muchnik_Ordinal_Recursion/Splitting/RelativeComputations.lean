module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalCertificates

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical.Routing

open scoped Computability Classical
open Nat

noncomputable section

variable {R A B Q : ℕ → Prop} {f g x y z : ℕ → ℕ}

def Dec (B A : ℕ → Prop) := Total B (bit A)

theorem test (a : Total B f) : Dec B (fun n => f n = 0) :=
  total_iff.mp (le_of_test a fun _ => Iff.rfl)

theorem true_dec : Dec B (fun _ => True) := by
  simpa using test (Total.const (R := B) 0)

theorem diff (a : Total B f) (b : Total B g) : Total B (fun i => f i - g i) := by
  have u : Primrec (fun i => (unpair i).1 - (unpair i).2) :=
    Primrec.nat_sub.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  simpa only [unpair_pair] using (Total.prim (Primrec.nat_iff.mp u)).comp (a.pair b)

theorem before (a : Total B f) (b : Total B g) : Dec B (fun i => f i < g i) :=
  by simpa using test (a.lt b)

theorem equal (a : Total B f) (b : Total B g) : Dec B (fun n => f n = g n) := by
  apply total_iff.mp
  apply le_of_test ((diff a b).sum (diff b a))
  intro i
  rw [Nat.add_eq_zero_iff, Nat.sub_eq_zero_iff_le, Nat.sub_eq_zero_iff_le, le_antisymm_iff]

namespace Dec

theorem val (u : Dec B A) : Total B (bit A) := u

theorem congr (u : Dec B A) (p : ∀ i, A i ↔ Q i) : Dec B Q :=
  (funext fun i => propext (p i) : A = Q) ▸ u

theorem comp (u : Dec B A) (b : Total B f) : Dec B (fun n => A (f n)) := u.val.comp b

theorem neg (u : Dec B A) : Dec B (fun i => ¬ A i) :=
  (test (u.val.branch (Total.const 1) (Total.const 0))).congr fun i => by
    by_cases a : A i <;> simp [bit, a]

theorem conj (u : Dec B A) (v : Dec B Q) : Dec B (fun i => A i ∧ Q i) :=
  (test (u.val.sum v.val)).congr fun _ => by simp only [Nat.add_eq_zero_iff, bit_zero]

theorem disj (u : Dec B A) (v : Dec B Q) : Dec B (fun i => A i ∨ Q i) :=
  (u.neg.conj v.neg).neg.congr fun _ => by simp only [not_and_or, not_not]

theorem implies (u : Dec B A) (v : Dec B Q) : Dec B (fun i => A i → Q i) :=
  (u.neg.disj v).congr fun _ => imp_iff_not_or.symm

theorem branch (u : Dec B A) (a : Total B f) (b : Total B g) :
    Total B (fun n => if A n then f n else g n) := by
  simpa only [bit_zero] using u.val.branch a b

end Dec

theorem someBelow {p : ℕ → ℕ → Prop} (b : Total B f)
    (a : Dec B (fun n => p (unpair n).1 (unpair n).2)) :
    Dec B (fun i => ∃ j < f i, p i j) := by
  apply (show Dec B _ from total_iff.mp (bounded_search a.val b)).congr
  intro i
  simp only [bit_zero, unpair_pair]

theorem allBelow {p : ℕ → ℕ → Prop} (b : Total B f)
    (a : Dec B (fun n => p (unpair n).1 (unpair n).2)) :
    Dec B (fun i => ∀ j < f i, p i j) := by
  apply (someBelow (p := fun i j => ¬ p i j) b a.neg).neg.congr
  intro i
  simp only [not_exists, not_and, not_not]

theorem loop {L : ℕ → ℕ → ℕ → ℕ} (a : Total B f) (b : Total B g)
    (t : Total B (fun i => L (unpair i).1 (unpair (unpair i).2).1 (unpair (unpair i).2).2)) :
    Total B (fun i => Nat.rec (f i) (L i) (g i)) := by
  have m : Total B (fun n => Nat.rec (f (unpair n).1) (L (unpair n).1) (unpair n).2) := by
    apply Nat.RecursiveIn.of_eq_tot (Nat.RecursiveIn.prec a t)
    intro n
    generalize unpair n = x
    obtain ⟨i, k⟩ := x
    induction k with
    | zero => exact Part.mem_some _
    | succ k ih =>
      exact Part.mem_bind_iff.mpr ⟨_, ih, by simp only [unpair_pair]; exact Part.mem_some _⟩
  simpa only [unpair_pair] using m.comp (Total.id.pair b)

end
end OrdinalRecursion.Splitting.Numerical.Routing
