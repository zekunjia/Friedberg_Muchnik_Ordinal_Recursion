module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.HalfJump
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.Approximation
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Criteria

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

open Eval

variable {A D F : Obj β → Prop} {X : Bool → Obj β → Prop} {L : ObjRel3 β}
  {R : Obj β → Obj β}

def JointTest (A : Obj β → Prop) (X : Bool → Obj β → Prop)
    (L : ObjRel3 β) (R : Obj β → Obj β) : Prop :=
  ∀ P N, H Mem A P N ↔ ∃ r, L P N r ∧ positive (X false) (R r) ∧ positive (X true) (R r)

theorem le_join_of_joint_test (h : IsSuccLimit β) (wk : Weak Mem (diagonal h) D)
    (a : Native1 Mem A) (l : Strict3 Mem L) (n : Native2 Mem (fun x y => R x = y))
    (t : JointTest A X L R) :
    Strong Mem A (join h (join h D (X false)) (join h D (X true))) := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  let Z := join h (X false) (X true)
  let U := fun r => (ops h).union (tagSupport (zeroObj h) (R r)) (tagSupport (oneObj h) (R r))
  have pos (r) : positive Z (U r) ↔ positive (X false) (R r) ∧ positive (X true) (R r) := by
    constructor
    · intro m
      exact ⟨fun x g => (join_zero h x).mp (m _ (((ops h).union_spec _ _ _).mpr
        (.inl (mem_tagSupport.mpr ⟨x, g, rfl⟩)))),
        fun x g => (join_one h x).mp (m _ (((ops h).union_spec _ _ _).mpr
        (.inr (mem_tagSupport.mpr ⟨x, g, rfl⟩))))⟩
    · rintro ⟨f, g⟩ x b
      rcases ((ops h).union_spec _ _ _).mp b with y | y
      · obtain ⟨z, m, rfl⟩ := mem_tagSupport.mp y
        exact (join_zero h z).mpr (f z m)
      · obtain ⟨z, m, rfl⟩ := mem_tagSupport.mp y
        exact (join_one h z).mpr (g z m)
  have u : Native2 Mem (fun r y => U r = y) := by
    have r := (@Term.coord (Obj β) 2 0).lift
    have y := (@Term.coord (Obj β) 2 1).lift
    have z := Term.last (v := coords (α := Obj β) 2)
    have i := simple_tagSupport (zeroObj h) z.simple
    have j := simple_tagSupport (oneObj h) z.simple
    have q := (i.ball (.mem .last y.lift)).conj ((j.ball (.mem .last y.lift)).conj
      (.ball y ((i.lift.mem_term .last).disj (j.lift.mem_term .last))))
    apply ((n.apply r z).conj (.matrix q)).ex.congr
    intro w
    change (∃ z, R (w 0) = z ∧ Join Mem (w 1) (tagSupport (zeroObj h) z)
      (tagSupport (oneObj h) z)) ↔ U (w 0) = w 1
    constructor
    · rintro ⟨_, rfl, f, g, m⟩
      exact obj_ext fun x => ((ops h).union_spec _ _ _).trans
        ⟨fun b => b.elim (f x) (g x), m x⟩
    · intro e
      rw [← e]
      exact ⟨_, rfl, (ops h).join _ _⟩
  have d : Strong Mem A (join h D Z) := by
    let S := fun P V => ∃ r, L P (ops h).empty r ∧ U r = V
    have s : StrictGraph Mem S := by
      have c := @Term.coord (Obj β) 2
      exact ((l.apply (c 0).lift (.param _) .last).conj (u.apply .last (c 1).lift).strict).ex
    apply strong_join_of_positive h wk a s
    intro P
    refine ((H.empty_right (ops h).empty_spec A P).symm.trans (t P (ops h).empty)).trans ?_
    constructor
    · rintro ⟨r, f, g⟩
      exact ⟨_, ⟨r, f, rfl⟩, (pos r).mpr g⟩
    · rintro ⟨_, ⟨r, f, rfl⟩, g⟩
      exact ⟨r, f, (pos r).mp g⟩
  exact d.trans ((join_le_iff h).mpr ⟨(le_join_left h).trans (le_join_left h),
    (join_le_iff h).mpr ⟨(le_join_right h).trans (le_join_left h),
      (le_join_right h).trans (le_join_right h)⟩⟩)

theorem encode_failure (h : IsSuccLimit β) {P : Obj β} {E : Obj β → Obj β → Prop}
    (n : Native2 Mem E) (tot : ∀ x, Mem x P → ∃! y, E x y)
    (onto : ∀ y, ∃ x, Mem x P ∧ E x y) (s : StrictPredicate Mem F) :
    ∃ W, Native1 Mem W ∧ ∀ Y, positive W (tagSupport Y P) ↔ ¬ F Y := by
  obtain ⟨Q, q, e⟩ := s.rejection h
  let R := fun y x => ∃ v, E x v ∧ Q y v
  have r : Native2 Mem R :=
    ((n.apply (Term.coord 1).lift .last).conj (q.apply (Term.coord 0).lift .last)).ex
  refine ⟨_, r.pack_pairs, fun Y => ?_⟩
  rw [e]
  constructor
  · rintro a ⟨v, nv⟩
    obtain ⟨x, m, ex⟩ := onto v
    obtain ⟨y, z, g, t, et, qt⟩ := a (pair Y x) (mem_tagSupport.mpr ⟨x, m, rfl⟩)
    obtain ⟨rfl, rfl⟩ := pair_eq.mp g
    obtain rfl := (tot x m).unique ex et
    exact nv qt
  · intro b z m
    obtain ⟨x, mx, rfl⟩ := mem_tagSupport.mp m
    obtain ⟨v, ex, _⟩ := tot x mx
    exact ⟨Y, x, rfl, v, ex, Classical.byContradiction fun no => b ⟨v, no⟩⟩

def OppositeAnswers (h : IsSuccLimit β) (P : Obj β) (F X : Obj β → Prop) :=
  ∀ e, ∃ Y, F Y ↔ ∃ U w, ¬ SectionOfCode h e (triple (tagSupport Y P) U w) ∧ positive X U

theorem not_complete_of_answers (h : IsSuccLimit β) {P : Obj β}
    {W Y : Obj β → Prop} (d : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (y : Native1 Mem Y) (n : Native1 Mem W) (e : ∀ x, positive W (tagSupport x P) ↔ ¬ F x)
    (a : OppositeAnswers h P F Y) : ¬ Strong Mem (diagonal h) (join h D Y) := by
  intro c
  obtain ⟨S, s, t⟩ := positive_of_strong_join h d m y ((diagonal_complete h n).trans c)
  obtain ⟨k, code⟩ := (strictGraph_iff_code h).mp s
  obtain ⟨x, b⟩ := a k
  apply iff_not_self (a := F x)
  refine b.trans (Iff.trans ?_ ((t _).symm.trans (e x)))
  apply exists_congr
  intro U
  rw [code]
  exact exists_and_right

theorem split_of_encoded_test (h : IsSuccLimit β) (d : Native1 Mem D)
    (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D)
    (n : ∀ i, Native1 Mem (X i)) (l : Strict3 Mem L) (r : Native2 Mem (fun x y => R x = y))
    (t : JointTest (diagonal h) X L R) {P : Obj β}
    {W : Obj β → Prop} (nw : Native1 Mem W) (e : ∀ x, positive W (tagSupport x P) ↔ ¬ F x)
    (a : ∀ i, OppositeAnswers h P F (X i)) :
    NontrivialDegreeSplitting h (diagonal h) (fun i => join h D (X i)) ∧
      ∀ i, StrictlyBelow D (join h D (X i)) := by
  have nd (i) := join_native h d (n i)
  have split : NontrivialDegreeSplitting h (diagonal h) (fun i => join h D (X i)) :=
    ⟨nd, fun i => ⟨diagonal_complete h (nd i), not_complete_of_answers h d m (n i) nw e (a i)⟩,
      le_join_of_joint_test h wk (diagonal_native h) l r t,
      diagonal_complete h (join_native h (nd false) (nd true))⟩
  exact ⟨split, fun i => ⟨le_join_left h, fun b =>
    split.incomparable h i (b.trans (le_join_left h))⟩⟩

theorem split_of_joint_test (h : IsSuccLimit β) (d : Native1 Mem D)
    (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D)
    (n : ∀ i, Native1 Mem (X i)) (l : Strict3 Mem L) (r : Native2 Mem (fun x y => R x = y))
    (t : JointTest (diagonal h) X L R) {P : Obj β} {E : Obj β → Obj β → Prop}
    (ne : Native2 Mem E) (tot : ∀ x, Mem x P → ∃! y, E x y)
    (onto : ∀ y, ∃ x, Mem x P ∧ E x y) (s : StrictPredicate Mem F)
    (a : ∀ i, OppositeAnswers h P F (X i)) :
    NontrivialDegreeSplitting h (diagonal h) (fun i => join h D (X i)) ∧
      ∀ i, StrictlyBelow D (join h D (X i)) := by
  obtain ⟨W, nw, e⟩ := encode_failure h ne tot onto s
  exact split_of_encoded_test h d m wk n l r t nw e a

theorem split_of_projectum_rows (h : IsSuccLimit β) (hc : sigmaOneCof β < projectum β)
    (d : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D)
    (n : ∀ i, Native1 Mem (X i)) (l : Strict3 Mem L) (r : Native2 Mem (fun x y => R x = y))
    (t : JointTest (diagonal h) X L R) (s : StrictPredicate Mem F)
    (a : ∀ i, OppositeAnswers h (point h (proper_projectum h (hc.trans_le (projectum_le h))))
      F (X i)) :
    NontrivialDegreeSplitting h (diagonal h) (fun i => join h D (X i)) ∧
      ∀ i, StrictlyBelow D (join h D (X i)) := by
  obtain ⟨E, e⟩ := presentation h hc.le
  refine split_of_joint_test h d m wk n l r t
    (P := point h (proper_projectum h (hc.trans_le (projectum_le h)))) e.native e.total ?_ s a
  intro y
  obtain ⟨x, q⟩ := e.list.onto y
  exact ⟨x, e.list.domain _ _ q, q⟩

end OrdinalRecursion.Splitting
