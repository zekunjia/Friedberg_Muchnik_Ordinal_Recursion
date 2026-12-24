module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalFinite
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalBound

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical

open Ordinal Order Eval Pairing
open scoped Computability

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} (e : Enumeration h)
  {A R B Q : ℕ → Prop}

theorem le_of_test {f : ℕ → ℕ} (c : Total Q f) (p : ∀ i, A i ↔ f i = 0) :
    oracle A ≤ᵀ oracle Q := by
  apply total_iff.mpr
  convert c.branch (Total.const 0) (Total.const 1) using 1
  funext i
  split
  · next k => exact bit_zero.mpr ((p _).mpr k)
  · next k => exact bit_one.mpr (mt (p i).mp k)

theorem bounded_search {f m : ℕ → ℕ} (a : Total Q f) (b : Total Q m) :
    oracle (fun i => ∃ j < m i, f (Nat.pair i j) = 0) ≤ᵀ oracle Q := by
  let g := fun n => if (Nat.unpair (Nat.unpair n).2).2 = 0 then 0
    else f (Nat.pair (Nat.unpair n).1 (Nat.unpair (Nat.unpair n).2).1)
  have v : Total Q g := (Total.right.comp Total.right).branch (Total.const 0)
    (a.comp (Total.left.pair (Total.left.comp Total.right)))
  let L (i k : ℕ) : ℕ := Nat.rec 1 (fun j y => g (Nat.pair i (Nat.pair j y))) k
  have l : Total Q (fun n => L (Nat.unpair n).1 (Nat.unpair n).2) := by
    apply Nat.RecursiveIn.of_eq_tot (Nat.RecursiveIn.prec (Total.const 1) v)
    intro n
    generalize Nat.unpair n = x
    obtain ⟨i, k⟩ := x
    induction k with
    | zero => exact Part.mem_some _
    | succ k ih => exact Part.mem_bind_iff.mpr ⟨_, ih, Part.mem_some _⟩
  apply le_of_test (l.comp (Total.id.pair b))
  intro i
  simp only [Nat.unpair_pair]
  generalize m i = k
  induction k with
  | zero => simp [L]
  | succ k ih =>
    change _ ↔ g (Nat.pair i (Nat.pair k (L i k))) = 0
    simp only [g, Nat.unpair_pair]
    split
    · next z =>
      simp only [Nat.unpair_pair] at z
      obtain ⟨j, t, a⟩ := ih.mpr z
      exact iff_of_true ⟨j, Nat.lt_succ_of_lt t, a⟩ rfl
    · next z =>
      simp only [Nat.unpair_pair] at z
      refine ⟨?_, fun t => ⟨k, Nat.lt_succ_self _, t⟩⟩
      rintro ⟨j, t, a⟩
      rcases (Nat.le_of_lt_succ t).eq_or_lt with b | b
      · exact b ▸ a
      · exact (z (ih.mp ⟨j, b, a⟩)).elim

theorem Total.lt {f g : ℕ → ℕ} (a : Total Q f) (b : Total Q g) :
    Total Q (fun n => if f n < g n then 0 else 1) := by
  have p : Primrec (fun n => if (Nat.unpair n).1 < (Nat.unpair n).2 then 0 else 1) :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair)) (Primrec.const 0) (Primrec.const 1)
  simpa only [Nat.unpair_pair] using (Total.prim (Primrec.nat_iff.mp p)).comp (a.pair b)

def certificate (k n m j z : ℕ) := Nat.pair (Nat.pair k n) (Nat.pair m (Nat.pair j z))

def bound (v : ℕ) := (Nat.unpair (Nat.unpair v).2).1

def output (v : ℕ) := (Nat.unpair (Nat.unpair (Nat.unpair v).2).2).1

def check (v : ℕ) :=
  Nat.pair (Nat.unpair (Nat.unpair v).1).1
    (Nat.pair (Nat.pair (Nat.pair (Nat.unpair (Nat.unpair v).1).2 (bound v)) (output v))
      (Nat.unpair (Nat.unpair (Nat.unpair v).2).2).2)

theorem bound_total : Total Q bound := Total.left.comp Total.right

theorem output_total : Total Q output := Total.left.comp (Total.right.comp Total.right)

theorem check_total : Total Q check :=
  (Total.left.comp Total.left).pair
    ((((Total.right.comp Total.left).pair bound_total).pair output_total).pair
      (Total.right.comp (Total.right.comp Total.right)))

def negativeMember (v j : ℕ) :=
  Mem (tag h j) (e.E (Nat.unpair (output v)).2)

theorem negativeMember_total (r : Oracle h R) (u : oracle R ≤ᵀ oracle Q)
    {f g : ℕ → ℕ} (a : Total Q f) (b : Total Q g) :
    Total Q (fun i => bit (negativeMember e (f i)) (g i)) := by
  have m : oracle (fun i => Mem (e.E (Nat.unpair i).1) (e.E (Nat.unpair i).2)) ≤ᵀ oracle Q :=
    r.decide u (on_pairs e (F := Mem) (.matrix (Bounded.mem (.coord 0) (.coord 1))))
      (on_pairs e (F := fun x y => ¬ Mem x y) (.matrix (Bounded.mem (.coord 0) (.coord 1)).neg))
  have w := (total_iff.mp m).comp
    (((r.tagIndex e u).comp b).pair (Total.right.comp (output_total.comp a)))
  convert w using 1
  funext i
  have b := oracle_congr (R := negativeMember e (f i)) (i := g i)
    (A := fun i => Mem (e.E (Nat.unpair i).1) (e.E (Nat.unpair i).2))
    (j := Nat.pair (e.E.symm (tag h (g i))) (Nat.unpair (output (f i))).2)
    (by simp [negativeMember])
  exact Part.some_inj.mp b

def Bad (R A : ℕ → Prop) (v : ℕ) :=
  ¬ R (check v) ∨ ∃ j < bound v, negativeMember e v j ∧ A j

theorem bad_semi (r : Oracle h R) (a : CE R A) : Semi R (Bad e R A) := by
  obtain ⟨k, u⟩ := r.universal _ ((r.native_iff h).mpr a)
  have d : Total R (fun n => (Nat.unpair (Nat.unpair n).2).1) := Total.left.comp Total.right
  have p := (d.lt (bound_total.comp Total.left)).sum
    ((negativeMember_total e r TuringReducible.rfl Total.left d).sum
      (Total.call ((Total.const k).pair Total.right)))
  refine ⟨_, (Total.call (check_total.comp Total.left)).branch p (Total.const 0), fun i => ?_⟩
  simp only [Nat.unpair_pair, Bad]
  constructor
  · rintro (x | ⟨j, b, m, y⟩)
    · exact ⟨0, ite_eq_right (mt bit_zero.mp x)⟩
    · obtain ⟨z, y⟩ := (u j).mp y
      exact ⟨Nat.pair j z, by simp [Nat.add_eq_zero_iff, bit_zero, b, m, y]⟩
  · rintro ⟨v, w⟩
    split at w
    · simp only [Nat.add_eq_zero_iff, bit_zero] at w
      exact .inr ⟨_, by simpa using w.1, w.2.1,
        (u _).mpr ⟨(Nat.unpair v).2, by rw [Nat.pair_unpair]; exact w.2.2⟩⟩
    · next q => exact .inl (mt bit_zero.mpr q)

theorem bad_le (r : Oracle h R) (u : oracle R ≤ᵀ oracle Q) (a : oracle A ≤ᵀ oracle Q) :
    oracle (Bad e R A) ≤ᵀ oracle Q := by
  have g := (negativeMember_total e r u Total.left Total.right).sum ((total_iff.mp a).comp Total.right)
  have b : oracle (fun i => ∃ j < bound i, negativeMember e i j ∧ A j) ≤ᵀ oracle Q := by
    simpa only [Nat.unpair_pair, Nat.add_eq_zero_iff, bit_zero] using bounded_search g bound_total
  apply le_of_test (((total_iff.mp u).comp check_total).branch (total_iff.mp b) (Total.const 0))
  intro i
  split
  · next z => simp [Bad, bit_zero, bit_zero.mp z]
  · next z => exact iff_of_true (.inl (mt bit_zero.mpr z)) rfl

def Halts (R A : ℕ → Prop) (i : ℕ) := ∃ v, ¬ Bad e R A (Nat.pair i v)

theorem halts_ce (r : Oracle h R) (A : ℕ → Prop) : CE (merge R A) (Halts e R A) :=
  Semi.ce ⟨_, total_iff.mp (complement_le (bad_le e r (merge_left _ _) (merge_right _ _))),
    fun i => by simp only [Halts, bit_zero]⟩

theorem halts_complete (r : Oracle h R) (a : CE R A) (b : CE (merge R A) B) :
    ∃ k, ∀ n, B n ↔ Halts e R A (Nat.pair k n) := by
  obtain ⟨G, g, eq⟩ := finite_query h r a b
  obtain ⟨k, d⟩ := r.universal _ (graph_native e g)
  refine ⟨k, fun n => ?_⟩
  rw [eq]
  constructor
  · rintro ⟨m, U, V, p, q⟩
    obtain ⟨z, w⟩ := (d (Nat.pair (Nat.pair n m) (index e U V))).mp (by simp [index, p])
    refine ⟨Nat.pair m (Nat.pair (index e U V) z), ?_⟩
    simp only [Bad, check, bound, output, negativeMember, Nat.unpair_pair, w, not_true, false_or]
    rintro ⟨j, lt, x, y⟩
    exact q j lt (by simpa [index] using x) y
  · rintro ⟨v, w⟩
    obtain ⟨m, u, rfl⟩ : ∃ m u, v = Nat.pair m u :=
      ⟨_, _, (Nat.pair_unpair v).symm⟩
    obtain ⟨j, z, rfl⟩ : ∃ j z, u = Nat.pair j z :=
      ⟨_, _, (Nat.pair_unpair u).symm⟩
    simp only [Bad, check, bound, output, negativeMember, Nat.unpair_pair, not_or, not_not] at w
    have p := (d _).mpr ⟨_, w.1⟩
    simp only [Nat.unpair_pair] at p
    exact ⟨_, _, _, p, fun l u x y => w.2 ⟨l, u, x, y⟩⟩

theorem halts_jump (r : Oracle h R) (a : CE R A) : Jump (merge R A) (Halts e R A) := by
  refine ⟨halts_ce e r _, fun B b => ?_⟩
  obtain ⟨k, d⟩ := halts_complete e r a b
  exact le_of_test (Total.call ((Total.const k).pair Total.id)) fun i => (d i).trans bit_zero.symm

end OrdinalRecursion.Splitting.Numerical
