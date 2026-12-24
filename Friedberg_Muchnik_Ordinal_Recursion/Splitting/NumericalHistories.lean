module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalOperations

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical.Inversion

open scoped Classical Computability

variable {R : ℕ → Prop} {x y z : ℕ → ℕ}

def drop (v : ℕ) (n : ℕ) := Nat.rec (motive := fun _ => ℕ) v (fun _ a => snd a) n

def read (s v j : ℕ) := if j < s then fst (drop v (s - (j+1))) else 0

theorem read_total (a : Total R x) (b : Total R y) (c : Total R z) :
    Total R (fun i => read (x i) (y i) (z i)) :=
  branch (lt c a) (first (iteration (s := fun _ _ v => snd v) b
    (fun _ _ w => second w) (sub a (suc c)))) (constant _)

theorem drop_push (v j n : ℕ) : drop (Nat.pair j v) (n+1) = drop v n := by
  induction n with
  | zero => simp [drop, snd]
  | succ n ih => exact congrArg snd ih

noncomputable def history (F : ℕ → (ℕ → ℕ) → ℕ) (s : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun t v => Nat.pair (F t (read t v)) v) s

noncomputable def run (F : ℕ → (ℕ → ℕ) → ℕ) (s : ℕ) := F s (read s (history F s))

def before (f : ℕ → ℕ) (s j : ℕ) := if j < s then f j else 0

theorem run_eq (F : ℕ → (ℕ → ℕ) → ℕ) (s : ℕ) :
    run F s = F s (before (run F) s) := by
  suffices ∀ t j, j < t → read t (history F t) j = run F j by
    refine congrArg (F s) (funext fun j => ?_)
    by_cases b : j < s
    · exact (this s j b).trans (ite_eq_left b).symm
    · simp [read, before, b]
  intro t
  induction t with
  | zero => exact fun j a => (Nat.not_lt_zero j a).elim
  | succ t ih =>
    intro j b
    have h : history F (t+1) = Nat.pair (run F t) (history F t) := rfl
    rcases (Nat.le_of_lt_succ b).eq_or_lt with rfl | u
    · simp [read, h, drop, fst]
    · rw [read, ite_eq_left b, h,
        show t + 1 - (j+1) = (t - (j+1)) + 1 by omega, drop_push]
      simpa only [read, ite_eq_left u] using ih j u

def Computed (R : ℕ → Prop) (F : ℕ → (ℕ → ℕ) → ℕ) :=
  ∀ {t v : ℕ → ℕ}, Total R t → Total R v → Total R (fun i => F (t i) (read (t i) (v i)))

theorem run_total {F : ℕ → (ℕ → ℕ) → ℕ} (p : Computed R F) : Total R (run F) := by
  have a : Total R (history F) := iteration (s := fun _ t v => Nat.pair (F t (read t v)) v)
    (constant 0) (fun _ b c => (p b c).pair c) Total.id
  exact p Total.id a

end OrdinalRecursion.Splitting.Numerical.Inversion
