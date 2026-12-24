module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.SupportFamilies
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PartitionBound
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Degrees

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}} {A B D : Obj β → Prop} {X Y : Bool → Obj β → Prop}

/-- A partition into incomparable sets whose join is strictly weaker than the source. -/
def IncomparablePartitionWithSmallerJoin (h : IsSuccLimit β)
    (A : Obj β → Prop) (X : Bool → Obj β → Prop) :=
  Partition A X ∧ (∀ i, ¬ Strong Mem (X i) (X (!i))) ∧
    StrictlyBelow (join h (X false) (X true)) A

theorem sum_partition_with_smaller_join (h : IsSuccLimit β) (wk : Weak Mem (diagonal h) D)
    (a : Native1 Mem A) (d : NontrivialDegreeSplitting h B X) (v : ∀ i, Strong Mem D (X i))
    (l : StrictlyBelow B A) :
    ∃ Y, IncomparablePartitionWithSmallerJoin h (join h A (join h (X false) (X true))) Y ∧
      ∀ i, SameDegree (X i) (Y i) := by
  obtain ⟨C, p, s⟩ := partition_below_weak_oracle h wk a
  obtain ⟨q, e⟩ := tagged_partition h d.1
  let Y i := join h (C i) (tagged h X i)
  have y (i) : SameDegree (X i) (Y i) := ⟨(e i).1.trans (le_join_right h),
    (join_le_iff h).2 ⟨(s _).trans (v i), (e i).2⟩⟩
  have f := same_join h y
  refine ⟨Y, ⟨p.sum h q, fun i g => d.incomparable h i
    ((y i).1.trans (g.trans (y (!i)).2)), f.2.trans (le_join_right h), ?_⟩, y⟩
  exact fun z => l.2 ((le_join_left h).trans (z.trans (f.2.trans d.2.2.2)))

theorem no_partition_realizes_splitting_of_sum (h : IsSuccLimit β) (wk : Weak Mem (diagonal h) D)
    (parts : ∀ X, Partition A X → ∀ i, Strong Mem (X i) D ∨ SameDegree (X i) A)
    (m : Strong Mem D B) (s : StrictlyBelow B A) :
    ¬ ∃ Y, RealizesNontrivialSplitting h (join h A B) Y := by
  rintro ⟨Y, p, d⟩
  obtain ⟨U, V, u, v, e⟩ := p.columns h
  have high : Strong Mem (join h A B) A := (join_le_iff h).2 ⟨Strong.refl _ _, s.1⟩
  have low (i) : Strong Mem (Y i) B := by
    have b : Strong Mem (U i) D := by
      apply (parts U u i).resolve_right
      intro g
      apply (d.2.1 i).2
      rw [e]
      exact high.trans (g.2.trans (le_join_left h))
    rw [e]
    exact (join_le_iff h).2 ⟨b.trans m, v.le_of_half h wk m i⟩
  exact s.2 ((le_join_left h).trans (d.2.2.1.trans ((join_le_iff h).2 ⟨low false, low true⟩)))

namespace Friedman

variable {A D : Obj height.{u} → Prop} {X Y : Bool → Obj height.{u} → Prop}

theorem comparable_parts (p : Partition A X)
    (d : ∀ i, Strong Mem (X i) D ∨ SameDegree (X i) A)
    (l : Strong Mem D A) (a : Native1 Mem D) (b : Native1 Mem (fun x => ¬ D x)) :
    Strong Mem (X false) (X true) ∨ Strong Mem (X true) (X false) := by
  rcases d false with f|f <;> rcases d true with t|t
  · by_cases z : Strong Mem (X true) (fun _ => False)
    · exact .inr (z.trans (empty_le limit))
    · exact .inl (f.trans (recursive_below_nonzero (p.native true) z a b))
  · exact .inl (f.trans (l.trans t.2))
  · exact .inr (t.trans (l.trans f.2))
  · exact .inl (f.1.trans t.2)

theorem changing_representatives (a : Native1 Mem A) (n : Native1 Mem D)
    (m : Native1 Mem (fun x => ¬ D x)) (w : Weak Mem (diagonal limit) D)
    (d : FamilyDichotomy (positive A)) (p : NontrivialDegreeSplitting limit A X)
    (q : NontrivialDegreeSplitting limit (X false) Y) :
    (∀ Z, Partition A Z → Strong Mem (Z false) (Z true) ∨ Strong Mem (Z true) (Z false)) ∧
    (∃ B, Native1 Mem B ∧ SameDegree A B ∧
      (∃ Z, IncomparablePartitionWithSmallerJoin limit B Z ∧ ∀ i, StrictlyBelow D (Z i)) ∧
      ¬ ∃ Z, RealizesNontrivialSplitting limit B Z) ∧
    (∃ C, Native1 Mem C ∧ SameDegree A C ∧
      ∃ Z, RealizesNontrivialSplitting limit C Z ∧ ∀ i, StrictlyBelow D (Z i)) := by
  have r := split_above p n m false
  have l : StrictlyBelow D A := ⟨r.1.trans (p.2.1 false).1,
    fun b => r.2 ((p.2.1 false).1.trans b)⟩
  have parts := fun Z u => part_dichotomy d n m w l (X := Z) u
  refine ⟨fun Z u => comparable_parts u (parts Z u) l.1 n m, ?_, ?_⟩
  · let B := join limit (Y false) (Y true)
    have b : Native1 Mem B := join_native limit (q.1 false) (q.1 true)
    have g : StrictlyBelow B A := ⟨q.2.2.2.trans (p.2.1 false).1,
      fun s => (p.2.1 false).2 (s.trans q.2.2.2)⟩
    have u := split_above q n m
    obtain ⟨Z, v, f⟩ := sum_partition_with_smaller_join limit w a q (fun i => (u i).1) (p.2.1 false)
    refine ⟨_, join_native limit a b, ⟨le_join_left limit,
      (join_le_iff limit).2 ⟨Strong.refl _ _, g.1⟩⟩, ⟨Z, v, ?_⟩,
      no_partition_realizes_splitting_of_sum limit w parts (r.1.trans q.2.2.1) g⟩
    exact fun i => ⟨(u i).1.trans (f i).1, fun k => (u i).2 ((f i).1.trans k)⟩
  · refine ⟨_, join_native limit (p.1 false) (p.1 true), p.2.2,
      _, p.tagged limit, ?_⟩
    exact split_above (p.tagged limit).2 n m

end Friedman
end OrdinalRecursion.Splitting
