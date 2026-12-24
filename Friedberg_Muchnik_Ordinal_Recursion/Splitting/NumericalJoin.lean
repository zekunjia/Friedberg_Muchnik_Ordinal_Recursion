module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalTransfer
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Join

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical

open Ordinal Order Eval Pairing
open scoped Computability

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} (e : Enumeration h)
  {X Y : Obj β → Prop} {A B R Q : ℕ → Prop}

theorem Total.of_graph {g : ℕ → ℕ}
    (p : Semi Q (fun n => g (Nat.unpair n).1 = (Nat.unpair n).2)) : Total Q g := by
  obtain ⟨f, a, t⟩ := p
  let F (i : ℕ) := f (Nat.pair (Nat.pair (Nat.unpair i).1 (Nat.unpair (Nat.unpair i).2).1)
    (Nat.unpair (Nat.unpair i).2).2)
  have b : Total Q F := a.comp
    ((Total.left.pair (Total.left.comp Total.right)).pair (Total.right.comp Total.right))
  apply Nat.RecursiveIn.of_eq_tot (Nat.RecursiveIn.comp (Total.left (R := Q)) (Nat.RecursiveIn.rfind b))
  intro i
  obtain ⟨k, u⟩ := (t (Nat.pair i (g i))).mp (by simp)
  have w : F (Nat.pair i (Nat.pair (g i) k)) = 0 := by simp [F, u]
  have d : (search (fun n => Part.some (F n)) i).Dom :=
    Nat.rfind_dom.mpr ⟨_, (Part.mem_map_iff _).mpr ⟨_, Part.mem_some _, decide_eq_true w⟩,
      fun _ => trivial⟩
  obtain ⟨n, s⟩ := Part.dom_iff_mem.mp d
  have z := (Part.mem_some_iff.mp (search_iff.mp s).1).symm
  simp only [F, Nat.unpair_pair] at z
  have g := (t _).mpr ⟨_, z⟩
  exact Part.mem_bind_iff.mpr ⟨_, s, Part.mem_some_iff.mpr (by simpa using g)⟩

theorem on_pairs {F : Obj β → Obj β → Prop} (f : Native2 Mem F) :
    Native1 Mem (Numbers h (fun n => F (e.E (Nat.unpair n).1) (e.E (Nat.unpair n).2))) := by
  apply numbers_native h (F := fun n => ∃ P N, Question e n P N ∧ F P N)
  · have n := (@Term.coord (Obj β) 1 0).lift.lift
    have P := (Term.last (v := coords (α := Obj β) 1)).lift
    exact (((question_native e).apply n P .last).conj (f.apply P .last)).ex.ex
  · intro n
    simp only [question_tag, and_assoc, exists_and_left, exists_eq_left']

theorem on_numbers {F : Obj β → Obj β → Prop} (f : Native2 Mem F) :
    Native1 Mem (Numbers h (fun n => F (tag h (Nat.unpair n).1) (tag h (Nat.unpair n).2))) := by
  apply numbers_native h (F := fun n => ∃ i j, Decode n i j ∧ F i j)
  · have n := (@Term.coord (Obj β) 1 0).lift.lift
    have i := (Term.last (v := coords (α := Obj β) 1)).lift
    exact (((native_decode h).apply n i .last).conj (f.apply i .last)).ex.ex
  · intro n
    simp only [decode_nat, and_assoc, exists_and_left, exists_eq_left]

theorem Oracle.operation (r : Oracle h R) (u : oracle R ≤ᵀ oracle Q) {g : Obj β → Obj β}
    (p : Native2 Mem (fun x y => g x = y)) : Total Q (fun n => e.E.symm (g (e.E n))) := by
  apply Total.of_graph
  simpa only [Equiv.symm_apply_eq] using r.semi u (on_pairs e p)

theorem Oracle.predicate (r : Oracle h R) (u : oracle R ≤ᵀ oracle Q)
    (a : Native1 Mem X) (b : Native1 Mem (fun x => ¬ X x)) :
    oracle (fun i => X (e.E i)) ≤ᵀ oracle Q :=
  r.decide u ((r.native_iff h).mpr ((r.indices_iff h e).mp a))
    ((r.native_iff h).mpr ((r.indices_iff h e).mp b))

theorem Oracle.tagIndex (r : Oracle h R) (u : oracle R ≤ᵀ oracle Q) :
    Total Q (fun n => e.E.symm (tag h n)) := by
  have p : Native2 Mem (fun x y => At h e.E y x) := e.graph.apply (.coord 1) (.coord 0)
  apply Total.of_graph
  simp only [Equiv.symm_apply_eq]
  simpa only [at_tag, eq_comm] using r.semi u (on_numbers p)

theorem slice_index (r : Oracle h R) (u : oracle R ≤ᵀ oracle Q) (k : Obj β) :
    Total Q (fun n => index e (slice k (e.E (Nat.unpair n).1)) (slice k (e.E (Nat.unpair n).2))) := by
  have p : Native2 Mem (fun x y => slice k x = y) := .matrix
    ((simple_slice k (Term.coord 0).simple).eq (Term.coord 1).simple)
  have a := r.operation e u p
  exact (a.comp Total.left).pair (a.comp Total.right)

theorem join_le (r : Oracle h R)
    (u : oracle (Z e R X) ≤ᵀ oracle Q) (v : oracle (Z e R Y) ≤ᵀ oracle Q) :
    oracle (Z e R (join h X Y)) ≤ᵀ oracle Q := by
  have a := (R_le_Z e R X).trans u
  have b := total_iff.mp ((answers_le_Z e R X).trans u)
  have c := total_iff.mp ((answers_le_Z e R Y).trans v)
  have t : oracle (fun n => ValidTags h (e.E n)) ≤ᵀ oracle Q :=
    r.predicate e a (.matrix (bounded_validTags h (Term.coord 0).simple))
      (.matrix (bounded_validTags h (Term.coord 0).simple).neg)
  have m := ((total_iff.mp t).comp Total.left).sum
    ((b.comp (slice_index e r a (zeroObj h))).sum (c.comp (slice_index e r a (oneObj h))))
  apply merge_le a
  apply total_iff.mpr
  convert m.branch (Total.const 0) (Total.const 1) using 1
  funext n
  split
  · next k =>
      simp only [Nat.add_eq_zero_iff, bit_zero, answers_index] at k
      exact bit_zero.mpr ((join_supports h _ _).mpr k)
  · next k =>
      simp only [Nat.add_eq_zero_iff, bit_zero, answers_index] at k
      exact bit_one.mpr (fun z => k ((join_supports h _ _).mp z))

theorem join_equiv (r : Oracle h R) :
    oracle (Z e R (join h X Y)) ≡ᵀ oracle (merge (Z e R X) (Z e R Y)) :=
  ⟨join_le e r (merge_left _ _) (merge_right _ _),
    merge_le ((strong_iff e r).mp (le_join_left h)) ((strong_iff e r).mp (le_join_right h))⟩

end OrdinalRecursion.Splitting.Numerical
