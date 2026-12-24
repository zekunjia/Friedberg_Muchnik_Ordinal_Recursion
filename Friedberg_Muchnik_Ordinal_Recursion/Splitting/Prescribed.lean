module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PartitionBound
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Degrees
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Columns

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β)
  {A D : Obj β → Prop} {X Y O : Bool → Obj β → Prop}

theorem prescribe_on_columns (wk : Weak Mem (diagonal h) D)
    (bound : ∀ i, Strong Mem D (Y i))
    (n : Native1 Mem A) (tr : ∀ i, NativeTrace (O i)) (dis : ∀ x, O false x → ¬ O true x)
    (e : ∀ i, SameDegree (fun x => A x ∧ O i x) (Y i)) :
    ∃ X, Partition A X ∧ ∀ i, SameDegree (X i) (Y i) :=
  reserved_columns h n tr dis bound e (partition_below_weak_oracle h wk
    (SigmaOne.conj n (SigmaOne.conj ((tr false).signs h).2 ((tr true).signs h).2)))

/-- Any two β-r.e. degrees at least that of a weak oracle for the diagonal
occur on a β-r.e. partition of the diagonal. The diagonal is strongly reducible
to the join of the parts exactly when the prescribed degrees have complete join. -/
theorem prescribe_on_diagonal (wk : Weak Mem (diagonal h) D)
    (n : ∀ i, Native1 Mem (Y i))
    (bound : ∀ i, Strong Mem D (Y i)) :
    ∃ X, Partition (diagonal h) X ∧ (∀ i, SameDegree (X i) (Y i)) ∧
      (Strong Mem (diagonal h) (join h (X false) (X true)) ↔
        SameDegree (diagonal h) (join h (Y false) (Y true))) := by
  obtain ⟨O, tr, dis, e⟩ := diagonal_columns h n
  obtain ⟨X, p, m⟩ := prescribe_on_columns h wk bound (diagonal_native h) tr dis e
  exact ⟨X, p, m, fun g => ⟨g.trans (same_join h m).1,
    diagonal_complete h (join_native h (n false) (n true))⟩,
    fun g => g.1.trans (same_join h m).2⟩

theorem Partition.noninternal_trace (p : Partition A X)
    (fail : ¬ Strong Mem A (join h (X false) (X true))) :
    ∃ P, positive A P ∧ ∀ i, ¬ Internal (fun x => Mem x P ∧ X i x) := by
  by_contra! all
  apply fail
  refine (le_join_iff h).mpr ⟨fun P N U V W Z =>
    Join Mem P U W ∧ V = N ∧ Z = N, ?_, fun P N => ?_⟩
  · have t := @Term.coord (Obj β) 6
    exact .matrix (.conj (.join (t 0) (t 2) (t 4)) (.conj (.eq (t 3) (t 1)) (.eq (t 5) (t 1))))
  · constructor
    · rintro ⟨a, b⟩
      obtain ⟨i, S, e⟩ := all P a
      have pos (j) : H Mem (X j) (if j = i then S else remove P S) N := by
        refine ⟨?_, fun x m y => b x m (p.subset j y)⟩
        by_cases eq : j = i
        · rw [ite_eq_left eq, eq]
          exact fun x m => ((e x).mpr m).2
        · rw [ite_eq_right eq]
          intro x m
          obtain ⟨hx, no⟩ := mem_remove.mp m
          have y := p.other i (a x hx) (fun u => no ((e x).mp ⟨hx, u⟩))
          have ne : j = !i := by cases i <;> cases j <;> simp_all only [Bool.not_false,
            Bool.not_true, not_true_eq_false, not_false_eq_true, Bool.false_eq_true, Bool.true_eq_false]
          exact ne.symm ▸ y
      have sub (j : Bool) : Included (if j = i then S else remove P S) P := by
        split
        · exact fun x m => ((e x).mpr m).1
        · exact fun x m => (mem_remove.mp m).1
      refine ⟨_, _, _, _, ⟨⟨sub false, sub true, ?_⟩, rfl, rfl⟩, pos false, pos true⟩
      intro x m
      have c : Mem x S ∨ Mem x (remove P S) :=
        or_iff_not_imp_left.mpr fun no => mem_remove.mpr ⟨m, no⟩
      cases i
      · simpa using c
      · simpa using c.symm
    · rintro ⟨U, _, W, _, ⟨j, rfl, rfl⟩, ⟨a, b⟩, c, d⟩
      exact ⟨fun x m => (p.cover x).mpr ((j.2.2 x m).imp (a x) (c x)),
        fun x m y => ((p.cover x).mp y).elim (b x m) (d x m)⟩

/-- For β∗ ≤ cf_Σ₁(β) < β the diagonal has a partition into tame sets
whose join does not strongly compute the diagonal. On some positive support
neither color class is represented by a set in the level. -/
theorem diagonal_tame_partition (pc : projectum β ≤ sigmaOneCof β)
    (hc : sigmaOneCof β < β) :
    ∃ X, Partition (diagonal h) X ∧ (∀ i, Native1 Mem (positive (X i))) ∧
      ¬ Strong Mem (diagonal h) (join h (X false) (X true)) ∧
      ∃ P, positive (diagonal h) P ∧ ∀ i, ¬ Internal (fun x => Mem x P ∧ X i x) := by
  obtain ⟨X, p, t⟩ := exists_tame_partition h pc (diagonal_native h)
  obtain ⟨D, _, _, _, _, lt, ub⟩ := exists_half_jump h hc
  have below (i) := ub _ (p.native i) (.inr (t i))
  have fail : ¬ Strong Mem (diagonal h) (join h (X false) (X true)) :=
    fun r => lt.2 (r.trans ((join_le_iff h).mpr ⟨below false, below true⟩))
  exact ⟨X, p, t, fail, p.noninternal_trace h fail⟩

/-- If the Σ₁-cofinality is proper, the diagonal has a β-r.e. partition
into two sets bounded by the half-jump. The diagonal is not strongly reducible
to their join. At least one positive support has neither trace in Sβ. -/
theorem diagonal_partition_below_half_jump (hc : sigmaOneCof β < β) :
    ∃ D, Native1 Mem D ∧ Native1 Mem (fun x => ¬ D x) ∧ Weak Mem (diagonal h) D ∧
      StrictlyBelow (fun _ => False) D ∧ StrictlyBelow D (diagonal h) ∧
      ∃ X, Partition (diagonal h) X ∧ (∀ i, Strong Mem (X i) D) ∧
        ¬ Strong Mem (diagonal h) (join h (X false) (X true)) ∧
        ∃ P, positive (diagonal h) P ∧ ∀ i, ¬ Internal (fun x => Mem x P ∧ X i x) := by
  obtain ⟨D, n, m, wk, z, lt, _⟩ := exists_half_jump h hc
  obtain ⟨X, p, b⟩ := partition_below_weak_oracle h wk (diagonal_native h)
  have fail : ¬ Strong Mem (diagonal h) (join h (X false) (X true)) :=
    fun r => lt.2 (r.trans ((join_le_iff h).mpr ⟨b false, b true⟩))
  exact ⟨D, n, m, wk, z, lt, X, p, b, fail, p.noninternal_trace h fail⟩

theorem realize_splitting_on_diagonal (wk : Weak Mem (diagonal h) D)
    (d : NontrivialDegreeSplitting h (diagonal h) Y)
    (lt : ∀ i, StrictlyBelow D (Y i)) :
    ∃ X, RealizesNontrivialSplitting h (diagonal h) X ∧
      ∀ i, SameDegree (X i) (Y i) ∧ StrictlyBelow D (X i) := by
  obtain ⟨X, p, e, _⟩ := prescribe_on_diagonal h wk d.1 (fun i => (lt i).1)
  have self : SameDegree (diagonal h) (diagonal h) := ⟨Strong.refl _ _, Strong.refl _ _⟩
  exact ⟨X, ⟨p, d.replace h self p.native (fun i => (e i).symm)⟩,
    fun i => ⟨e i, (lt i).1.trans (e i).2, fun bad => (lt i).2 ((e i).2.trans bad)⟩⟩

/-- For cf_Σ₁(β) < β, every prescribed pair of β-r.e. degrees at
least the half-jump can be realized on the two pieces of the diagonal. -/
theorem diagonal_partitions_above_half_jump (hc : sigmaOneCof β < β) :
    ∃ D, Native1 Mem D ∧ Native1 Mem (fun x => ¬ D x) ∧ Weak Mem (diagonal h) D ∧
      StrictlyBelow (fun _ => False) D ∧ StrictlyBelow D (diagonal h) ∧
      ∀ Y : Bool → Obj β → Prop, (∀ i, Native1 Mem (Y i)) → (∀ i, Strong Mem D (Y i)) →
        ∃ X, Partition (diagonal h) X ∧ (∀ i, SameDegree (X i) (Y i)) ∧
          (Strong Mem (diagonal h) (join h (X false) (X true)) ↔
            SameDegree (diagonal h) (join h (Y false) (Y true))) := by
  obtain ⟨D, n, m, wk, z, lt, _⟩ := exists_half_jump h hc
  exact ⟨D, n, m, wk, z, lt, fun _ y b => prescribe_on_diagonal h wk y b⟩

end OrdinalRecursion.Splitting
