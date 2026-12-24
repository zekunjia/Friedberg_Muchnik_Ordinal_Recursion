module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalSearch
public import Mathlib.Computability.TuringDegree

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical

open scoped Classical Computability

noncomputable def bit (A : ℕ → Prop) (i : ℕ) : ℕ := if A i then 0 else 1

noncomputable def oracle (A : ℕ → Prop) : ℕ →. ℕ := fun i => Part.some (bit A i)

def CE (R A : ℕ → Prop) : Prop :=
  ∃ f, Nat.RecursiveIn {oracle R} f ∧ ∀ i, A i ↔ (f i).Dom

def Total (R : ℕ → Prop) (f : ℕ → ℕ) := Nat.RecursiveIn {oracle R} (fun i => Part.some (f i))

def Semi (R A : ℕ → Prop) : Prop :=
  ∃ f, Total R f ∧ ∀ i, A i ↔ ∃ k, f (Nat.pair i k) = 0

def merge (A B : ℕ → Prop) (n : ℕ) :=
  if (Nat.unpair n).1 = 0 then A (Nat.unpair n).2 else B (Nat.unpair n).2

variable {A B R : ℕ → Prop} {f g t : ℕ → ℕ}

theorem bit_zero {i} : bit A i = 0 ↔ A i := by simp [bit]

theorem bit_one {i} : bit A i = 1 ↔ ¬ A i := by simp [bit]

theorem left_merge (A B : ℕ → Prop) (n : ℕ) :
    merge A B (Nat.pair 0 n) ↔ A n := by simp [merge]

theorem right_merge (A B : ℕ → Prop) (n : ℕ) :
    merge A B (Nat.pair 1 n) ↔ B n := by simp [merge]

theorem total_iff : oracle A ≤ᵀ oracle R ↔ Total R (bit A) :=
  RecursiveIn.iff_nat

theorem Total.prim (a : Nat.Primrec f) : Total R f := a.recursiveIn

theorem Total.const (k : ℕ) : Total R (fun _ => k) := Total.prim (Nat.Primrec.const k)

theorem Total.id : Total R (fun n => n) := Total.prim Nat.Primrec.id

theorem Total.left : Total R (fun n => (Nat.unpair n).1) := Nat.RecursiveIn.left

theorem Total.right : Total R (fun n => (Nat.unpair n).2) := Nat.RecursiveIn.right

theorem Total.comp (u : Total R f) (v : Total R g) : Total R (fun i => f (g i)) :=
  Nat.RecursiveIn.of_eq_tot (Nat.RecursiveIn.comp u v) fun _ =>
    Part.mem_bind_iff.mpr ⟨_, Part.mem_some _, Part.mem_some _⟩

theorem Total.pair (u : Total R f) (v : Total R g) : Total R (fun i => Nat.pair (f i) (g i)) :=
  Nat.RecursiveIn.of_eq_tot (Nat.RecursiveIn.pair u v) fun _ =>
    Part.mem_bind_iff.mpr ⟨_, Part.mem_map _ (Part.mem_some _), Part.mem_map _ (Part.mem_some _)⟩

theorem Total.call (u : Total R f) : Total R (fun n => bit R (f n)) :=
  Total.comp (total_iff.mp TuringReducible.rfl) u

theorem Total.sum (u : Total R f) (v : Total R g) : Total R (fun i => f i + g i) := by
  have a : Primrec (fun n => (Nat.unpair n).1 + (Nat.unpair n).2) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  simpa only [Nat.unpair_pair] using (Total.prim (Primrec.nat_iff.mp a)).comp (u.pair v)

theorem Total.branch (q : Total R t) (u : Total R f) (v : Total R g) :
    Total R (fun i => if t i = 0 then f i else g i) := by
  have a : Primrec (fun n => if (Nat.unpair n).1 = 0 then (Nat.unpair (Nat.unpair n).2).1
      else (Nat.unpair (Nat.unpair n).2).2) := by
    have x := Primrec.fst.comp Primrec.unpair
    have y := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
    exact Primrec.ite (Primrec.eq.comp x (Primrec.const 0)) (Primrec.fst.comp y) (Primrec.snd.comp y)
  simpa only [Nat.unpair_pair] using (Total.prim (Primrec.nat_iff.mp a)).comp (q.pair (u.pair v))

theorem merge_left (A B) : oracle A ≤ᵀ oracle (merge A B) := by
  apply total_iff.mpr
  unfold bit
  simpa only [bit, left_merge] using (Total.call (R := merge A B) ((Total.const 0).pair Total.id))

theorem merge_right (A B) : oracle B ≤ᵀ oracle (merge A B) := by
  apply total_iff.mpr
  unfold bit
  simpa only [bit, right_merge] using (Total.call (R := merge A B) ((Total.const 1).pair Total.id))

theorem merge_le (u : oracle A ≤ᵀ oracle R) (v : oracle B ≤ᵀ oracle R) :
    oracle (merge A B) ≤ᵀ oracle R := by
  apply total_iff.mpr
  have q := Total.left.branch ((total_iff.mp u).comp Total.right) ((total_iff.mp v).comp Total.right)
  convert q using 1
  funext n
  unfold bit merge
  split <;> simp_all

theorem Semi.ce (p : Semi R A) : CE R A := by
  obtain ⟨f, a, e⟩ := p
  refine ⟨_, Nat.RecursiveIn.rfind a, fun i => ?_⟩
  rw [e]
  refine Iff.trans ?_ Nat.rfind_dom.symm
  constructor
  · rintro ⟨k, b⟩
    exact ⟨k, (Part.mem_map_iff _).mpr ⟨_, Part.mem_some _, decide_eq_true b⟩, fun _ => trivial⟩
  · rintro ⟨k, q, _⟩
    obtain ⟨_, m, z⟩ := (Part.mem_map_iff _).mp q
    exact ⟨k, (Part.mem_some_iff.mp m).symm.trans (of_decide_eq_true z)⟩

theorem Semi.decide (u : Semi R A) (v : Semi R (fun i => ¬ A i)) : oracle A ≤ᵀ oracle R := by
  obtain ⟨f, a, p⟩ := u
  obtain ⟨g, b, q⟩ := v
  let test (i : ℕ) := Nat.pair (Nat.unpair i).1 (Nat.unpair (Nat.unpair i).2).2
  let d (i : ℕ) := (Nat.unpair (Nat.unpair i).2).1
  have tc : Total R test := Total.left.pair (Total.right.comp Total.right)
  have dc : Total R d := Total.left.comp Total.right
  let F := fun i => if d i = 0 then f (test i) else g (test i)
  have h : Total R F := dc.branch (a.comp tc) (b.comp tc)
  let out := fun i => if (Nat.unpair i).1 = 0 then 0 else 1
  have o : Total R out := Total.left.branch (Total.const 0) (Total.const 1)
  apply total_iff.mpr
  apply Nat.RecursiveIn.of_eq_tot (Nat.RecursiveIn.comp o (Nat.RecursiveIn.rfind h))
  intro i
  have e : ∃ k, F (Nat.pair i k) = 0 := by
    by_cases z : A i
    · obtain ⟨k, hk⟩ := (p i).mp z
      exact ⟨Nat.pair 0 k, by simp [F, d, test, hk]⟩
    · obtain ⟨k, hk⟩ := (q i).mp z
      exact ⟨Nat.pair 1 k, by simp [F, d, test, hk]⟩
  have r : (search (fun i => Part.some (F i)) i).Dom := by
    obtain ⟨k, hk⟩ := e
    exact Nat.rfind_dom.mpr ⟨k, (Part.mem_map_iff _).mpr ⟨_, Part.mem_some _, decide_eq_true hk⟩,
      fun _ => trivial⟩
  obtain ⟨m, z⟩ := Part.dom_iff_mem.mp r
  have zero := Part.mem_some_iff.mp (search_iff.mp z).1
  refine Part.mem_bind_iff.mpr ⟨m, z, Part.mem_some_iff.mpr ?_⟩
  simp only [F, test, d, Nat.unpair_pair] at zero
  unfold out
  split
  · next t => rw [ite_eq_left t] at zero; exact bit_zero.mpr ((p i).mpr ⟨_, zero.symm⟩)
  · next t => rw [ite_eq_right t] at zero; exact bit_one.mpr ((q i).mpr ⟨_, zero.symm⟩)

end OrdinalRecursion.Splitting.Numerical
