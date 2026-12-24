module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalHistories

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical.Inversion

open Ordinal Order
open scoped Classical Computability

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {R S : ℕ → Prop}

abbrev Trace := ℕ → ℕ
abbrev Growth := ℕ → ℕ → ℕ → Prop

def visit (f : Trace) (d p s : ℕ) := d ≤ s ∧ fst (f (Nat.pair s d)) = p
def token (f : Trace) (d s : ℕ) := snd (f (Nat.pair s d))
def acts (f : Trace) (d p s : ℕ) := visit f d p s ∧ token f d s = 0

def threshold (f : Trace) (d p s b : ℕ) := b = s ∨
  ((∃ a < s, visit f d p a ∧ a ≤ b) ∧ ∀ t < s, ¬ (acts f d p t ∧ b ≤ t))

theorem threshold_exists (f : Trace) (d p s : ℕ) : ∃ b, threshold f d p s b := ⟨s, .inl rfl⟩

noncomputable def counter (f : Trace) (d p s : ℕ) := Nat.find (threshold_exists f d p s)

def enter (f : Trace) (j s : ℕ) :=
  let d := 2 * fst j
  d ≤ s ∧ token f d s = 0 ∧ snd j ≤ s ∧
    ∃ a < snd j + 1, visit f d (fst (f (Nat.pair s d))) a

def target (f : Trace) (j : ℕ) := ∃ s, enter f j s

def seen (f : Trace) (t j : ℕ) :=
  ∃ u < fst t + 1, Nat.pair u (2 * fst j) < t ∧ enter f j u

def trial (e : Enumeration h) (R : ℕ → Prop) (f : Trace) (t : ℕ) :=
  ∃ v < fst t + 1, let w := Nat.pair (snd t / 2) v
    bound w ≤ fst t ∧ R (check w) ∧
      ∀ j < bound w, ¬ (negativeMember e w j ∧ seen f t j)

def address (f : Trace) (s d : ℕ) := if d = 0 then 0 else f (Nat.pair s (d-1))

def stopped (f : Trace) (d p s : ℕ) := ∃ t < s, acts f d p t

noncomputable def step (e : Enumeration h) (R : ℕ → Prop) (G : Growth)
    (t : ℕ) (f : Trace) :=
  let s := fst t
  let d := snd t
  let p := address f s d
  let b := counter f d p s
  Nat.pair p (if d = 2 * (d / 2) then if G (d/2) b s then 0 else b+1
    else if stopped f d p s ∨ trial e R f t then 0 else 1)

def ComputableGrowth (R : ℕ → Prop) (G : Growth) :=
  ∀ {x y z : Trace}, Total R x → Total R y → Total R z →
    D R (fun i => G (x i) (y i) (z i))

def GrowthSpec (R S : ℕ → Prop) (G : Growth) :=
  ComputableGrowth R G ∧
    (∀ n, S n → ∃ b, ∀ k s, G n k s → k < b) ∧
    ∀ n, ¬ S n → ∀ k, ∃ a, ∀ s, a ≤ s → G n k s

def TraceSpec (e : Enumeration h) (R : ℕ → Prop) (G : Growth) (f : Trace) :=
  Total R f ∧ ∀ t, f t = step e R G t (before f t)

variable {x y z w : Trace} {f : ℕ → Trace}

def ComputedTrace (R : ℕ → Prop) (f : ℕ → Trace) :=
  ∀ {a b : Trace}, Total R a → Total R b → Total R (fun i => f (a i) (b i))

theorem visit_d (m : ComputedTrace R f) (a : Total R x) (b : Total R y) (c : Total R z) :
    D R (fun i => visit (f i) (x i) (y i) (z i)) :=
  both (le a c) (eq (first (m Total.id (c.pair a))) b)

theorem acts_d (m : ComputedTrace R f) (a : Total R x) (b : Total R y) (c : Total R z) :
    D R (fun i => acts (f i) (x i) (y i) (z i)) :=
  both (visit_d m a b c) (eq (second (m Total.id (c.pair a))) (constant 0))

theorem shift (m : ComputedTrace R f) (a : Total R x) :
    ComputedTrace R (fun i => f (x i)) := fun u => m (a.comp u)

theorem threshold_d (m : ComputedTrace R f) (a : Total R x) (b : Total R y)
    (c : Total R z) (k : Total R w) :
    D R (fun i => threshold (f i) (x i) (y i) (z i) (w i)) := by
  apply either (eq k c)
  apply both
  · apply bex c
    exact both (visit_d (shift m Total.left) (a.comp Total.left) (b.comp Total.left) Total.right)
      (le Total.right (k.comp Total.left))
  · apply ball c
    exact neg (both (acts_d (shift m Total.left) (a.comp Total.left) (b.comp Total.left) Total.right)
      (le (k.comp Total.left) Total.right))

theorem counter_t (m : ComputedTrace R f) (a : Total R x) (b : Total R y) (c : Total R z) :
    Total R (fun i => counter (f i) (x i) (y i) (z i)) :=
  minimum (p := fun i => threshold (f i) (x i) (y i) (z i)) (threshold_d (shift m Total.left) (a.comp Total.left) (b.comp Total.left)
    (c.comp Total.left) Total.right) (fun _ => threshold_exists _ _ _ _)

theorem enter_d (m : ComputedTrace R f) (a : Total R x) (b : Total R y) :
    D R (fun i => enter (f i) (x i) (y i)) := by
  have d := mul (constant 2) (first a)
  have v := m Total.id (b.pair d)
  refine both (le d b) (both (eq (second v) (constant 0)) (both (le (second a) b) ?_))
  apply bex (suc (second a))
  exact visit_d (shift m Total.left) (d.comp Total.left) ((first v).comp Total.left) Total.right

theorem seen_d (m : ComputedTrace R f) (a : Total R x) (b : Total R y) :
    D R (fun i => seen (f i) (x i) (y i)) := by
  apply bex (suc (first a))
  have d := mul (constant 2) (first (b.comp Total.left))
  exact both (lt (Total.right.pair d) (a.comp Total.left))
    (enter_d (shift m Total.left) (b.comp Total.left) Total.right)

theorem trial_d (e : Enumeration h) (r : Oracle h R) (m : ComputedTrace R f)
    (a : Total R x) : D R (fun i => trial e R (f i) (x i)) := by
  apply bex (suc (first a))
  have w := (half (second (a.comp Total.left))).pair Total.right
  have c := bound_total.comp w
  refine both (le c (first (a.comp Total.left)))
    (both (comp TuringReducible.rfl (check_total.comp w)) ?_)
  apply ball c
  apply neg
  exact both (le_of_test (negativeMember_total e r TuringReducible.rfl
    (w.comp Total.left) Total.right) (fun i => bit_zero.symm))
    (seen_d (shift m (first Total.left)) ((a.comp Total.left).comp Total.left) Total.right)

theorem step_t (e : Enumeration h) (r : Oracle h R) {G : Growth} (g : ComputableGrowth R G) :
    Computed R (step e R G) := by
  intro t v a b
  have m : ComputedTrace R (fun i => read (t i) (v i)) :=
    fun u w => read_total (a.comp u) (b.comp u) w
  have s := first a
  have d := second a
  have p : Total R (fun i => address (read (t i) (v i)) (fst (t i)) (snd (t i))) :=
    branch (eq d (constant 0)) (constant 0) (m Total.id (s.pair (sub d (constant 1))))
  have k := counter_t (f := fun i => read (t i) (v i)) m d p s
  refine p.pair (branch (eq d (mul (constant 2) (half d)))
    (branch (g (half d) k s) (constant 0) (suc k))
    (branch (either ?_ (trial_d e r (f := fun i => read (t i) (v i)) m a)) (constant 0) (constant 1)))
  apply bex s
  exact acts_d (shift (f := fun i => read (t i) (v i)) m Total.left) (d.comp Total.left) (p.comp Total.left) Total.right

theorem trace_exists (e : Enumeration h) (r : Oracle h R) {G : Growth} (g : ComputableGrowth R G) :
    ∃ f, TraceSpec e R G f :=
  ⟨run _, run_total (step_t e r g), run_eq _⟩

theorem target_ce {t : Trace} (a : Total R t) : CE R (target t) :=
  some_ce (p := enter t) (enter_d (f := fun _ => t) (fun _ => a.comp) Total.left Total.right)

end OrdinalRecursion.Splitting.Numerical.Inversion
