module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Joint
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Visibility

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

open Eval

variable {F D : Obj β → Prop} {X : Bool → Obj β → Prop}

theorem encode_failure_on_cofinality (h : IsSuccLimit β) (hc : sigmaOneCof β < β)
    (pc : projectum β ≤ sigmaOneCof β) (s : StrictPredicate Mem F) :
    ∃ W, Native1 Mem W ∧ ∀ Y, positive W (tagSupport Y (point h hc)) ↔ ¬ F Y := by
  obtain ⟨Q, q, e⟩ := s.rejection h
  obtain ⟨ℓ, _, cut, tails⟩ := omit_tail h pc
  have nq : Native2 Mem (fun y v => ¬ ¬ Q y v) := q.congr fun _ => not_not.symm
  have z : Native3 Mem (fun _ _ t => (ops h).empty = t) := .matrix (.eq (.param _) (.coord 2))
  have n := tails (fun y v => ¬ Q y v) (fun _ _ => (ops h).empty) nq z
  refine ⟨_, n.pack_pairs, fun Y => ?_⟩
  rw [e]
  constructor
  · rintro a ⟨v, nv⟩
    obtain ⟨x, y, g, _, good⟩ := a (pair Y (ℓ v)) (mem_tagSupport.mpr ⟨ℓ v, cut v, rfl⟩)
    obtain ⟨rfl, rfl⟩ := pair_eq.mp g
    exact (good v nv).elim (ZFSet.mem_irrefl _) ((ops h).empty_spec _)
  · intro b z m
    obtain ⟨x, mx, rfl⟩ := mem_tagSupport.mp m
    exact ⟨Y, x, rfl, mx, fun v nv => (b ⟨v, nv⟩).elim⟩

theorem split_of_positive_rows (h : IsSuccLimit β) {B : Obj β} (d : Native1 Mem D)
    (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D)
    (n : ∀ i, Native1 Mem (X i)) {L : Obj β → Obj β → Prop} (l : StrictGraph Mem L)
    (t : ∀ P, positive (diagonal h) P ↔ ∃ r, L P r ∧
      positive (X false) (tagSupport r B) ∧
      positive (X true) (tagSupport r B))
    (s : ∃ W, Native1 Mem W ∧ ∀ Y, positive W (tagSupport Y B) ↔ ¬ F Y) (a : ∀ i, OppositeAnswers h B F (X i)) :
    NontrivialDegreeSplitting h (diagonal h) (fun i => join h D (X i)) ∧
      ∀ i, StrictlyBelow D (join h D (X i)) := by
  obtain ⟨W, nw, e⟩ := s
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let L' := fun P N r => L P r ∧ negative (diagonal h) N
  have sl : Strict3 Mem L' := (l.apply (.coord 0) (.coord 2)).conj
    ((strict_negative (diagonal_native h)).apply (.coord 1))
  have r : Native2 Mem (fun x y => tagSupport x B = y) :=
    .matrix ((simple_binary tagCode (Term.coord 0).simple
      (Term.param B).simple).eq (Term.coord 1).simple)
  refine split_of_encoded_test h d m wk n sl r ?_ nw e a
  intro P N
  constructor
  · rintro ⟨p, q⟩
    obtain ⟨k, u, v⟩ := (t P).mp p
    exact ⟨k, ⟨u, q⟩, v⟩
  · rintro ⟨k, ⟨u, q⟩, v⟩
    exact ⟨(t P).mpr ⟨k, u, v⟩, q⟩

theorem split_of_cofinality_rows (h : IsSuccLimit β) (hc : sigmaOneCof β < β)
    (pc : projectum β ≤ sigmaOneCof β) (d : Native1 Mem D)
    (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D)
    (n : ∀ i, Native1 Mem (X i)) {L : Obj β → Obj β → Prop} (l : StrictGraph Mem L)
    (t : ∀ P, positive (diagonal h) P ↔ ∃ r, L P r ∧
      positive (X false) (tagSupport r (point h hc)) ∧
      positive (X true) (tagSupport r (point h hc)))
    (s : StrictPredicate Mem F) (a : ∀ i, OppositeAnswers h (point h hc) F (X i)) :
    NontrivialDegreeSplitting h (diagonal h) (fun i => join h D (X i)) ∧
      ∀ i, StrictlyBelow D (join h D (X i)) := by
  exact split_of_positive_rows h d m wk n l t (encode_failure_on_cofinality h hc pc s) a

end OrdinalRecursion.Splitting
