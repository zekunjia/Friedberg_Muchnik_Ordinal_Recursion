module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalEncoding

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical

open Ordinal Order Eval Pairing
open scoped Computability

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) {A R B : ℕ → Prop}
  {I : SupportFamily β} {Y : Obj β → Prop}

def FiniteNumbers (U : Obj β) := ∃ n, Included U (tag h n)

theorem extend_bound {U : Obj β} {n m : ℕ} (p : Included U (tag h n)) (b : n ≤ m) :
    Included U (tag h m) := by
  intro x u
  obtain ⟨i, a, rfl⟩ := (below_tag h).mp (p x u)
  exact (tag_mem h _ _).mpr (a.trans_le b)

def finiteNumbers : SupportFamily β where
  allows := FiniteNumbers h
  empty := fun g => ⟨0, fun x a => ((ops g).empty_spec x a).elim⟩
  union := by
    rintro _ _ _ f ⟨n, a⟩ ⟨m, b⟩
    exact ⟨max n m, fun x u => (f.2.2 x u).elim
      (extend_bound h a (le_max_left _ _) x) (extend_bound h b (le_max_right _ _) x)⟩

theorem simulates_number : Simulates h (finiteNumbers h) (Numbers h A) (oracle A) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let E := (ops h).empty
  let S := (ops h).singleton
  have small (n : ℕ) : (finiteNumbers h).allows (S (tag h n)) := by
    refine ⟨n + 1, fun x a => ?_⟩
    obtain rfl := ((ops h).singleton_spec x _).mp a
    exact (tag_mem h _ _).mpr (Nat.lt_succ_self n)
  refine ⟨fun x y U V => (y = tag h 0 ∧ Mem x U) ∨ (y = tag h 1 ∧ Mem x V), ?_, ?_, ?_⟩
  · have c := @Term.coord (Obj β) 4
    exact .matrix (((Bounded.eq (c 1) (.param _)).conj (.mem (c 0) (c 2))).disj
      ((Bounded.eq (c 1) (.param _)).conj (.mem (c 0) (c 3))))
  · rintro i o U V m (⟨d, x⟩ | ⟨d, x⟩)
    · exact Part.mem_some_iff.mpr (((tag_eq h).mp d).trans
        (bit_zero.mpr ((numbers_tag h).mp (m.1 _ x))).symm)
    · exact Part.mem_some_iff.mpr (((tag_eq h).mp d).trans
        (bit_one.mpr (mt (numbers_tag h).mpr (m.2 _ x))).symm)
  · intro i o m
    obtain rfl : o = bit A i := Part.mem_some_iff.mp m
    have t := ((ops h).singleton_spec (tag h i) (tag h i)).mpr rfl
    by_cases a : A i
    · refine ⟨_, E, small i, (finiteNumbers h).empty h, ⟨?_, fun x v =>
        ((ops h).empty_spec x v).elim⟩, fun U V x _ => .inl ⟨(tag_eq h).mpr (bit_zero.mpr a), x _ t⟩⟩
      intro x u
      obtain rfl := ((ops h).singleton_spec x _).mp u
      exact (numbers_tag h).mpr a
    · refine ⟨E, _, (finiteNumbers h).empty h, small i, ⟨fun x v =>
        ((ops h).empty_spec x v).elim, ?_⟩, fun U V _ x =>
        .inr ⟨(tag_eq h).mpr (bit_one.mpr a), x _ t⟩⟩
      intro x u
      obtain rfl := ((ops h).singleton_spec x _).mp u
      exact mt (numbers_tag h).mp a

theorem simulates_presentation (r : Oracle h R) : Simulates h I Y (oracle R) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  apply Simulates.base h (R := fun x y => (y = tag h 0 ∧ Numbers h R x) ∨
    (y = tag h 1 ∧ Numbers h (fun i => ¬ R i) x))
  · have c := @Term.coord (Obj β) 2
    exact ((SigmaOne.matrix (Bounded.eq (R := Mem) (c 1) (.param _))).conj
      (r.yes.apply (c 0))).disj ((SigmaOne.matrix (Bounded.eq (c 1) (.param _))).conj
      (r.no.apply (c 0)))
  · intro i o
    by_cases p : R i <;> simp [oracle, numbers_tag, tag_eq, bit, p]

theorem oracle_congr {i j : ℕ} (u : R i ↔ A j) : oracle R i = oracle A j := by
  by_cases b : R i
  · simp [oracle, bit, b, u.mp b]
  · simp [oracle, bit, b, mt u.mpr b]

theorem Simulates.merge (u : Simulates h I Y (oracle R)) (v : Simulates h I Y (oracle A)) :
    Simulates h I Y (oracle (merge R A)) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨F, f, a, p⟩ := u
  obtain ⟨G, g, b, q⟩ := v
  refine ⟨fun x y U V => ∃ i j, Decode x i j ∧
    ((i = tag h 0 ∧ F j y U V) ∨ (i ≠ tag h 0 ∧ G j y U V)), ?_, ?_, ?_⟩
  · have c (i : Fin 4) := (@Term.coord (Obj β) 4 i).lift.lift
    have i := (Term.last (v := coords (α := Obj β) 4)).lift
    have z := Bounded.eq (R := Mem) i (.param (tag h 0))
    exact (((native_decode h).apply (c 0) i .last).conj
      (((SigmaOne.matrix z).conj (f.apply .last (c 1) (c 2) (c 3))).disj
        ((SigmaOne.matrix z.neg).conj (g.apply .last (c 1) (c 2) (c 3))))).ex.ex
  · rintro n o U V m ⟨i, j, d, l⟩
    obtain ⟨rfl, rfl⟩ := (decode_nat h).mp d
    rcases l with ⟨s, y⟩ | ⟨s, y⟩
    · rw [oracle_congr (A := R) (j := (Nat.unpair n).2) (by simp [Numerical.merge, (tag_eq h).mp s])]
      exact a _ _ _ _ m y
    · rw [oracle_congr (A := A) (j := (Nat.unpair n).2)
        (by simp [Numerical.merge, mt (tag_eq h).mpr s])]
      exact b _ _ _ _ m y
  · intro n o t
    by_cases w : (Nat.unpair n).1 = 0
    · have k : o ∈ oracle R (Nat.unpair n).2 := by
        rw [oracle_congr (A := Numerical.merge R A) (j := n) (by simp [Numerical.merge, w])]
        exact t
      exact (p _ _ k).imp fun U V y => ⟨_, _, (decode_nat h).mpr ⟨rfl, rfl⟩,
        .inl ⟨(tag_eq h).mpr w, y⟩⟩
    · have k : o ∈ oracle A (Nat.unpair n).2 := by
        rw [oracle_congr (A := Numerical.merge R A) (j := n) (by simp [Numerical.merge, w])]
        exact t
      exact (q _ _ k).imp fun U V y => ⟨_, _, (decode_nat h).mpr ⟨rfl, rfl⟩,
        .inr ⟨mt (tag_eq h).mp w, y⟩⟩

def Verified (A : ℕ → Prop) (F : Four β) (x U V : Obj β) :=
  ∃ i m, Decode x i m ∧ Included U m ∧ Included V m ∧
    (Cut (sigmaOneCof β) m ∧ ∀ z, Mem z m → ¬ Mem z U ∨ Numbers h A z) ∧
    ∃ o, Cut ω o ∧ F i o U V

theorem verified_native (a : Native1 Mem (Numbers h A)) {F : Four β} (f : Native4 Mem F) :
    Native3 Mem (Verified h A F) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let v := coords (α := Obj β) 3
  have c (i : Fin 3) := (@Term.coord (Obj β) 3 i).lift.lift
  have i := (Term.last (v := v)).lift
  have m := Term.last (v := Bind v)
  have t := ((SigmaOne.matrix (Bounded.mem .last (c 1).lift).neg).disj (a.apply .last))
    |>.forall_below_sigmaOneCof h m
  have s := ((SigmaOne.matrix (Bounded.cut h (omega0_le_of_isSuccLimit h) .last)).conj
    (f.apply i.lift .last (c 1).lift (c 2).lift)).ex
  exact (((native_decode h).apply (c 0) i m).conj
    ((SigmaOne.matrix (bounded_included (c 1).simple m.simple)).conj
      ((SigmaOne.matrix (bounded_included (c 2).simple m.simple)).conj (t.conj s)))).ex.ex

theorem finite_query (r : Oracle h R) (a : CE R A) (b : CE (merge R A) B) :
    ∃ G : ObjRel3 β, Native3 Mem G ∧ ∀ n, B n ↔ ∃ m U V,
      G (tag h (Nat.pair n m)) U V ∧ ∀ j < m, Mem (tag h j) V → ¬ A j := by
  obtain ⟨f, c, t⟩ := b
  have s := (simulates_presentation h r).merge h (simulates_number h (A := A))
  obtain ⟨F, p, sound, complete⟩ := Simulates.recursiveIn h
    (fun g (u : g ∈ ({oracle (merge R A)} : Set (ℕ →. ℕ))) =>
      (Set.mem_singleton_iff.mp u).symm ▸ s) c
  refine ⟨_, verified_native h ((r.native_iff h).mpr a) p, fun n => ?_⟩
  rw [t, Part.dom_iff_mem]
  constructor
  · rintro ⟨o, z⟩
    obtain ⟨U, V, ⟨l, g⟩, ⟨k, v⟩, good, w⟩ := complete n o z
    let m := max l k
    refine ⟨m, U, V, ⟨_, _, (decode_pair h).mpr ⟨rfl, rfl⟩, extend_bound h g (le_max_left l k),
      extend_bound h v (le_max_right l k), ⟨finite_cut h m, ?_⟩,
      _, cut_tag h o, w U V (fun _ => id) (fun _ => id)⟩, ?_⟩
    · exact fun x _ => or_iff_not_imp_left.mpr fun u => good.1 x (not_not.mp u)
    · exact fun j _ y => mt (numbers_tag h).mpr (good.2 _ y)
  · rintro ⟨m, U, V, ⟨i, l, d, g, v, ⟨_, pos⟩, y, k, w⟩, neg⟩
    obtain ⟨rfl, rfl⟩ := (decode_pair h).mp d
    obtain ⟨o, rfl⟩ := (number_iff h).mp k
    refine ⟨o, sound n o U V ⟨fun x p => (pos x (g x p)).resolve_left (not_not.mpr p), ?_⟩ w⟩
    intro x p
    obtain ⟨j, b, rfl⟩ := (below_tag h).mp (v x p)
    exact mt (numbers_tag h).mp (neg j b p)

end OrdinalRecursion.Splitting.Numerical
