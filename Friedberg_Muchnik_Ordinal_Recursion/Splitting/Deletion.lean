module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Columns
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Zero

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u

variable {β : Ordinal.{u}} {A B R : Obj β → Prop} {X Y : Bool → Obj β → Prop}

theorem NativeTrace.complement (t : NativeTrace R) : NativeTrace (fun x => ¬ R x) := by
  have eq (P T) (a : TraceOf R P T) : TraceOf (fun x => ¬ R x) P (remove P T) := by
    intro x
    rw [mem_remove, a]
    exact and_congr_right (fun m => by simp [m])
  constructor
  · have c := @Term.coord (Obj β) 2
    have m := (c 1).lift.simple.eq (simple_remove (c 0).lift.simple Term.last.simple)
    refine ((t.native.apply (c 0).lift .last).conj (.matrix m)).ex.congr ?_
    intro w
    constructor
    · rintro ⟨T, a, e⟩
      rw [show w 1 = remove (w 0) T from e]
      exact eq _ _ a
    · intro b
      obtain ⟨T, a⟩ := t.total (w 0)
      exact ⟨T, a, obj_ext fun x => (b x).trans (eq _ _ a x).symm⟩
  · intro P
    obtain ⟨T, a⟩ := t.total P
    exact ⟨_, eq _ _ a⟩

theorem NativeTrace.zero (h : IsSuccLimit β) (t : NativeTrace R) :
    SameDegree R (fun _ => False) := by
  apply (degree_zero_iff h).2
  refine ((t.native.apply (.coord 0) (.coord 0)).conj
    (t.native.apply (.coord 1) (.param (ops h).empty))).congr ?_
  intro w
  constructor
  · rintro ⟨a, b⟩
    exact ⟨fun x m => ((a x).1 m).2, fun x m y => (ops h).empty_spec x ((b x).2 ⟨m, y⟩)⟩
  · rintro ⟨a, b⟩
    exact ⟨fun x => ⟨fun m => ⟨m, a x m⟩, And.left⟩,
      fun x => ⟨fun m => ((ops h).empty_spec x m).elim, fun m => (b x m.1 m.2).elim⟩⟩

theorem NativeTrace.deletion (h : IsSuccLimit β) (t : NativeTrace R)
    (z : Strong Mem (fun x => A x ∧ R x) (fun _ => False)) :
    SameDegree A (fun x => A x ∧ ¬ R x) := by
  let B := fun x => A x ∧ R x
  let D := fun x => A x ∧ ¬ R x
  have e : A = fun x => B x ∨ D x := by
    funext x
    exact propext ⟨fun a => (em (R x)).imp (And.intro a) (And.intro a),
      fun p => p.elim And.left And.left⟩
  have g : Strong Mem (fun x => B x ∨ D x) D :=
    (t.separate h (fun _ m => m.2) (fun _ m => m.2)).trans
      ((join_le_iff h).2 ⟨z.trans (empty_le h), Strong.refl _ _⟩)
  exact ⟨Eq.mpr (congrArg (fun f => Strong Mem f D) e) g, t.complement.restrict⟩

theorem NativeTrace.deletion_source (h : IsSuccLimit β) (t : NativeTrace R)
    (s : ∀ x, R x → A x) : SameDegree A (fun x => A x ∧ ¬ R x) := by
  apply t.deletion h
  have e : (fun x => A x ∧ R x) = R := funext fun x =>
    propext ⟨And.right, fun r => ⟨s x r, r⟩⟩
  rw [e]
  exact (t.zero h).1

theorem partition_restrict (h : IsSuccLimit β) (p : Partition A X) (t : NativeTrace R)
    (s : ∀ x, R x → A x) : Partition R (fun i x => X i x ∧ R x) := by
  refine ⟨fun i => SigmaOne.conj (p.native i) (t.signs h).1, fun x => ?_,
    fun x l r => p.disjoint x l.1 r.1⟩
  exact ⟨fun a => ((p.cover x).1 (s x a)).imp (fun m => ⟨m, a⟩) (fun m => ⟨m, a⟩),
    fun m => m.elim And.right And.right⟩

theorem partition_adjoin (h : IsSuccLimit β) (s : ∀ x, R x → A x)
    (p : Partition (fun x => A x ∧ ¬ R x) X) (q : Partition R Y) :
    Partition A (fun i x => X i x ∨ Y i x) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  refine ⟨fun i => SigmaOne.disj (p.native i) (q.native i), fun x => ?_, ?_⟩
  · constructor
    · intro a
      by_cases r : R x
      · exact ((q.cover x).1 r).imp Or.inr Or.inr
      · exact ((p.cover x).1 ⟨a, r⟩).imp Or.inl Or.inl
    · exact fun m => m.elim (fun l => l.elim (fun k => (p.subset false k).1)
        (fun k => s x (q.subset false k))) (fun l => l.elim (fun k => (p.subset true k).1)
        (fun k => s x (q.subset true k)))
  · rintro x (a | b) (c | d)
    · exact p.disjoint x a c
    · exact (p.subset false a).2 (q.subset true d)
    · exact (p.subset true c).2 (q.subset false b)
    · exact q.disjoint x b d

theorem exists_partition_with_empty (a : Native1 Mem A) (i : Bool) :
    ∃ X, Partition A X ∧ X i = (fun _ => False) := by
  have f : Native1 Mem (fun _ : Obj β => False) :=
    (SigmaOne.matrix (Bounded.eq (R := Mem) (@Term.coord (Obj β) 1 0) (.coord 0)).neg).congr
      (fun _ => iff_of_false (fun k => k rfl) id)
  cases i
  · refine ⟨fun b x => if b then A x else False, ⟨?_, fun x => ?_, ?_⟩, rfl⟩
    · intro b
      cases b
      · exact f
      · exact a
    · simp
    · exact fun _ m => False.elim m
  · refine ⟨fun b x => if b then False else A x, ⟨?_, fun x => ?_, ?_⟩, rfl⟩
    · intro b
      cases b
      · exact a
      · exact f
    · simp
    · exact fun _ _ m => m

/-- Deleting a region with a total β-r.e. trace preserves both piece degrees in
every β-r.e. partition exactly when all β-r.e. partitions of the region have
both pieces of strong degree zero. -/
theorem deletion_iff (h : IsSuccLimit β) (a : Native1 Mem A) (t : NativeTrace R)
    (s : ∀ x, R x → A x) :
    (∀ X, Partition A X → ∀ i, SameDegree (X i) (fun x => X i x ∧ ¬ R x)) ↔
      ∀ Y, Partition R Y → ∀ i, SameDegree (Y i) (fun _ => False) := by
  constructor
  · intro d Y q i
    have n : Native1 Mem (fun x => A x ∧ ¬ R x) := SigmaOne.conj a (t.signs h).2
    obtain ⟨X, p, m⟩ := exists_partition_with_empty n i
    have g := d _ (partition_adjoin h s p q) i
    have e : (fun x => X i x ∨ Y i x) = Y i := by rw [m]; simp
    have f : (fun x => (X i x ∨ Y i x) ∧ ¬ R x) = (fun _ => False) := by
      funext x
      rw [m]
      exact propext ⟨fun l => l.2 (q.subset i (l.1.resolve_left id)), False.elim⟩
    exact Eq.mp (congrArg₂ SameDegree e f) g
  · intro d X p i
    exact t.deletion h (d _ (partition_restrict h p t s) i).1

theorem adjoin_zero_pieces (h : IsSuccLimit β) (t : NativeTrace R) (s : ∀ x, R x → A x)
    (z : ∀ Y, Partition R Y → ∀ i, SameDegree (Y i) (fun _ => False))
    (p : Partition (fun x => A x ∧ ¬ R x) X) (q : Partition R Y) :
    Partition A (fun i x => X i x ∨ Y i x) ∧
      ∀ i, SameDegree (fun x => X i x ∨ Y i x) (X i) := by
  refine ⟨partition_adjoin h s p q, fun i => ?_⟩
  have e : (fun x => (X i x ∨ Y i x) ∧ ¬ R x) = X i := by
    funext x
    exact propext ⟨fun m => m.1.resolve_right (fun a => m.2 (q.subset i a)),
      fun a => ⟨.inl a, (p.subset i a).2⟩⟩
  have f : (fun x => (X i x ∨ Y i x) ∧ R x) = Y i := by
    funext x
    exact propext ⟨fun m => m.1.resolve_left (fun a => (p.subset i a).2 m.2),
      fun a => ⟨.inr a, q.subset i a⟩⟩
  have g := t.deletion h (A := fun x => X i x ∨ Y i x) (by rw [f]; exact (z Y q i).1)
  rwa [e] at g

end OrdinalRecursion.Splitting
