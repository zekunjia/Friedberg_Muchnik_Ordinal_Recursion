module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowAssignment
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowNecessity
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FamilyDegrees

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  {A D : Obj β → Prop} {B : Bool → Obj β → Prop} {C : Obj β}

include l in
/-- For cf_Σ₁(β) < β∗ and A strictly above the half-jump D, the
two positive-support comparisons characterize the pairs of degrees
above or equal to D realized by partitions of A. The cover may reserve
any given C in Sβ contained in A for use by both colors. -/
theorem low_partition_iff (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) (a : Native1 Mem A) (top : StrictlyBelow D A)
    (b : ∀ i, Native1 Mem (B i)) (up : ∀ i, Strong Mem D (B i)) (c : positive A C) :
    (∃ X, Partition A X ∧ ∀ i, SameDegree (X i) (B i)) ↔
    ∃ V : LowCover A, V.Reserved C ∧ ∀ i,
      Offers (positive (B i)) (V.inner i) ∧ Offers (V.outer i) (positive (B i)) := by
  constructor
  · rintro ⟨X, p, e⟩
    obtain ⟨V, r, u⟩ := LowCover.from_partition h l a c p
    refine ⟨V, r, fun i => ?_⟩
    have lo := (up i).trans (e i).2
    have eq := (offers_equiv_iff h n m wk (b i) (p.native i)).mpr
      ((add_lower h (up i)).trans ((e i).symm.trans (add_lower h lo).symm))
    exact ⟨eq.1.trans h (u i).1, (u i).2.trans h eq.2⟩
  · rintro ⟨V, _, u⟩
    obtain ⟨X, p, t⟩ := V.sandwich h l
    obtain ⟨Y, y, e⟩ := modify_partition h (l.trans_le (projectum_le h)) a n m wk top.2 p
    refine ⟨Y, y, fun i => (e i).trans (SameDegree.trans ?_ (add_lower h (up i)))⟩
    exact (offers_equiv_iff h n m wk (p.native i) (b i)).mp
      ⟨(t i).2.trans h (u i).2, (u i).1.trans h (t i).1⟩

include l in
/-- In the same cofinality range, failure of the individual comparisons
and success of the joint comparison characterize strict splitting with
both degrees at least the half-jump. -/
theorem low_full_split_iff (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) (a : Native1 Mem A) (top : StrictlyBelow D A)
    (c : positive A C) :
    (∃ Y, FullSplit h A Y ∧ ∀ i, Strong Mem D (Y i)) ↔
    ∃ V : LowCover A, V.Reserved C ∧
      (∀ i, ¬ Offers (positive A) (V.outer i)) ∧
      Offers (positive A) (Together (V.inner false) (V.inner true)) := by
  constructor
  · rintro ⟨Y, ⟨p, _, strict, j⟩, up⟩
    obtain ⟨V, r, u⟩ := LowCover.from_partition h l a c p
    refine ⟨V, r, fun i o => (strict i).2 ?_, ?_⟩
    · have t := (offers_iff h n m wk a (p.native i)).mp (o.trans h (u i).2)
      exact (le_join_right h).trans (t.trans (add_lower h (up i)).1)
    · have k := (up false).trans (le_join_left h (B := Y true))
      have q := (offers_iff h n m wk a (join_native h (p.native false) (p.native true))).mpr
        ((add_lower h top.1).1.trans (j.1.trans (add_lower h k).2))
      exact q.trans h ((positive_join_equivalent h _ _).1.trans h
        ((u false).1.together h (u true).1))
  · rintro ⟨V, _, strict, joint⟩
    obtain ⟨X, p, t⟩ := V.sandwich h l
    obtain ⟨Y, y, e⟩ := modify_partition h (l.trans_le (projectum_le h)) a n m wk top.2 p
    have up (i) : Strong Mem D (Y i) := (le_join_left h).trans (e i).2
    have low (i) : Strong Mem (Y i) A := (e i).1.trans
      (((offers_iff h n m wk (p.native i) a).mp (p.positive_offers h i)).trans
        (add_lower h top.1).1)
    refine ⟨Y, ⟨y, y.native, fun i => ⟨low i, ?_⟩, ?_, (join_le_iff h).mpr
      ⟨low false, low true⟩⟩, up⟩
    · intro q
      have g := (offers_iff h n m wk a (p.native i)).mpr
        ((add_lower h top.1).1.trans (q.trans (e i).1))
      exact strict i (g.trans h (t i).2)
    · have j := joint.trans h (((t false).1.together h (t true).1).trans h
        (positive_join_equivalent h _ _).2)
      have g := (offers_iff h n m wk a (join_native h (p.native false) (p.native true))).mp j
      exact (le_join_right h).trans (g.trans ((join_le_iff h).mpr
        ⟨(up false).trans (le_join_left h), join_mono h (X := X) (Y := Y)
          (fun i => (le_join_right h).trans (e i).2)⟩))

end OrdinalRecursion.Splitting
