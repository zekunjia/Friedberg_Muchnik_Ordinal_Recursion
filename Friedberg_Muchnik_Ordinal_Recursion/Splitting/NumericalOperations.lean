module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalCertificates

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical.Inversion

open scoped Classical Computability

variable {R S P Q : ℕ → Prop} {f g : ℕ → ℕ}

abbrev D (R P : ℕ → Prop) := oracle P ≤ᵀ oracle R

def fst (n : ℕ) := (Nat.unpair n).1
def snd (n : ℕ) := (Nat.unpair n).2

theorem first (a : Total R f) : Total R (fun i => fst (f i)) := Total.left.comp a
theorem second (a : Total R f) : Total R (fun i => snd (f i)) := Total.right.comp a

theorem constant (n : ℕ) : Total R (fun _ => n) := Total.const n

theorem lift (a : Total R f) (b : D S R) : Total S f :=
  Nat.RecursiveIn.subst a (by intro g u; obtain rfl := Set.mem_singleton_iff.mp u; exact total_iff.mp b)

theorem bin {p : ℕ → ℕ → ℕ} (r : Primrec₂ p) (a : Total R f) (b : Total R g) :
    Total R (fun i => p (f i) (g i)) := by
  have e := r.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  simpa only [Nat.unpair_pair] using (Total.prim (Primrec.nat_iff.mp e)).comp (a.pair b)

theorem sub (a : Total R f) (b : Total R g) : Total R (fun i => f i - g i) :=
  bin Primrec.nat_sub a b

theorem suc (a : Total R f) : Total R (fun i => f i + 1) := a.sum (constant _)

theorem mul (a : Total R f) (b : Total R g) : Total R (fun i => f i * g i) :=
  bin Primrec.nat_mul a b

theorem half (a : Total R f) : Total R (fun i => f i / 2) :=
  bin Primrec.nat_div a (constant 2)

theorem comp (a : D R P) (b : Total R f) : D R (fun i => P (f i)) :=
  le_of_test ((total_iff.mp a).comp b) fun _ => bit_zero.symm

theorem neg (a : D R P) : D R (fun i => ¬ P i) := complement_le a

theorem both (a : D R P) (b : D R Q) : D R (fun i => P i ∧ Q i) :=
  le_of_test ((total_iff.mp a).sum (total_iff.mp b)) fun i => by
    simp only [Nat.add_eq_zero_iff, bit_zero]

theorem either (a : D R P) (b : D R Q) : D R (fun i => P i ∨ Q i) := by
  convert neg (both (neg a) (neg b)) using 2
  tauto

theorem lt (a : Total R f) (b : Total R g) : D R (fun i => f i < g i) :=
  le_of_test (a.lt b) fun i => by simp

theorem le (a : Total R f) (b : Total R g) : D R (fun i => f i ≤ g i) := by
  simpa only [not_lt] using neg (lt b a)

theorem eq (a : Total R f) (b : Total R g) : D R (fun i => f i = g i) := by
  simpa only [le_antisymm_iff] using both (le a b) (le b a)

theorem branch (d : D R P) (a : Total R f) (b : Total R g) [DecidablePred P] :
    Total R (fun i => if P i then f i else g i) := by
  convert (total_iff.mp d).branch a b using 1
  funext i
  by_cases h : P i <;> simp [h, bit]

theorem bex {p : ℕ → ℕ → Prop} (m : Total R f)
    (a : D R (fun i => p (fst i) (snd i))) : D R (fun i => ∃ j < f i, p i j) := by
  simpa only [bit_zero, fst, snd, Nat.unpair_pair] using bounded_search (total_iff.mp a) m

theorem ball {p : ℕ → ℕ → Prop} (m : Total R f)
    (a : D R (fun i => p (fst i) (snd i))) : D R (fun i => ∀ j < f i, p i j) := by
  simpa only [not_exists, not_and, not_not] using
    neg (bex (p := fun i j => ¬ p i j) m (neg a))

theorem some_ce {p : ℕ → ℕ → Prop} (a : D R (fun i => p (fst i) (snd i))) :
    CE R (fun i => ∃ j, p i j) :=
  Semi.ce ⟨_, total_iff.mp a, fun i => by simp only [bit_zero, fst, snd, Nat.unpair_pair]⟩

theorem minimum {p : ℕ → ℕ → Prop} (a : D R (fun i => p (fst i) (snd i)))
    (u : ∀ i, ∃ j, p i j) : Total R (fun i => Nat.find (u i)) := by
  apply Nat.RecursiveIn.of_eq_tot (Nat.RecursiveIn.rfind (total_iff.mp a))
  intro i
  apply (search_iff (f := oracle (fun i => p (fst i) (snd i))) (i := i)).mpr
  refine ⟨Part.mem_some_iff.mpr ?_, fun j b => ⟨_, ?_, Part.mem_some _⟩⟩
  · symm
    simp only [bit_zero, fst, snd, Nat.unpair_pair, Nat.find_spec (u i)]
  · simp only [ne_eq, bit_zero, fst, snd, Nat.unpair_pair]
    exact Nat.find_min (u i) b

theorem iteration {s : ℕ → ℕ → ℕ → ℕ} {m : ℕ → ℕ}
    (a : Total R f) (b : ∀ {x y z : ℕ → ℕ}, Total R x → Total R y → Total R z →
      Total R (fun i => s (x i) (y i) (z i))) (c : Total R m) :
    Total R (fun i => Nat.rec (motive := fun _ => ℕ) (f i) (s i) (m i)) := by
  have e := b Total.left (first Total.right) (second Total.right)
  let L (i n : ℕ) := Nat.rec (motive := fun _ => ℕ) (f i) (s i) n
  have l : Total R (fun n => L (Nat.unpair n).1 (Nat.unpair n).2) := by
    apply Nat.RecursiveIn.of_eq_tot (Nat.RecursiveIn.prec a e)
    intro n
    generalize Nat.unpair n = x
    obtain ⟨i, k⟩ := x
    induction k with
    | zero => exact Part.mem_some _
    | succ k ih =>
      exact Part.mem_bind_iff.mpr ⟨_, ih, Part.mem_some_iff.mpr (by simp [L, fst, snd])⟩
  simpa only [Nat.unpair_pair] using l.comp (Total.id.pair c)

end OrdinalRecursion.Splitting.Numerical.Inversion
