module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ReservedBounds
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Degrees
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Modify

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

variable (h : IsSuccLimit β) {V W : Obj β → Obj β} {A B C D X Y : Obj β → Prop}

theorem add_lower (a : Strong Mem D A) : SameDegree (join h D A) A :=
  ⟨(join_le_iff h).mpr ⟨a, Strong.refl _ _⟩, le_join_right h⟩

theorem offers_equiv_iff (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) (a : Native1 Mem X) (b : Native1 Mem Y) :
    Equivalent (positive X) (positive Y) ↔ SameDegree (join h D X) (join h D Y) :=
  and_congr (offers_iff h n m wk a b) (offers_iff h n m wk b a)

theorem partition_degrees_iff_positive (hc : sigmaOneCof β < β)
    {B : Bool → Obj β → Prop} (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) (a : Native1 Mem A) (top : StrictlyBelow D A)
    (b : ∀ i, Native1 Mem (B i)) (up : ∀ i, Strong Mem D (B i)) :
    (∃ X, Partition A X ∧ ∀ i, SameDegree (X i) (B i)) ↔
    ∃ X, Partition A X ∧ ∀ i, Equivalent (positive (X i)) (positive (B i)) := by
  constructor
  · rintro ⟨X, p, e⟩
    refine ⟨X, p, fun i => ?_⟩
    have lo := (up i).trans (e i).2
    exact (offers_equiv_iff h n m wk (p.native i) (b i)).mpr
      ((add_lower h lo).trans ((e i).trans (add_lower h (up i)).symm))
  · rintro ⟨X, p, s⟩
    obtain ⟨Y, y, e⟩ := modify_partition h hc a n m wk top.2 p
    refine ⟨Y, y, fun i => ?_⟩
    have eq := (offers_equiv_iff h n m wk (p.native i) (b i)).mp (s i)
    exact (e i).trans (eq.trans (add_lower h (up i)))

/-- When the projectum is at most the Σ₁-cofinality and the latter is below β,
separated increasing families characterize the pairs of enumerable degrees
at or above the half-jump realized by partitions of a set strictly above it. -/
theorem prescribed_by_families_iff (h : IsSuccLimit β)
    (pc : projectum β ≤ sigmaOneCof β) (hc : sigmaOneCof β < β)
    {A D : Obj β → Prop} {B : Bool → Obj β → Prop}
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) (a : Native1 Mem A) (top : StrictlyBelow D A)
    (b : ∀ i, Native1 Mem (B i)) (up : ∀ i, Strong Mem D (B i)) :
    (∃ X, Partition A X ∧ ∀ i, SameDegree (X i) (B i)) ↔
    ∃ V : Bool → Obj β → Obj β, (∀ i, IncreasingFamily (V i)) ∧
      SeparatedOn A (V false) (V true) ∧
      ∀ i, Equivalent (RestrictedPositive A (V i)) (positive (B i)) :=
  (partition_degrees_iff_positive h hc n m wk a top b up).trans
    (partition_families_iff h pc a (fun i => positive (B i)))

theorem Equivalent.symm (a : Equivalent X Y) : Equivalent Y X := ⟨a.2, a.1⟩

include h in
theorem Equivalent.together (a : Equivalent X A) (b : Equivalent Y B) :
    Equivalent (Together X Y) (Together A B) :=
  ⟨a.1.together h b.1, a.2.together h b.2⟩

theorem positive_add (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) (a : Native1 Mem A) :
    Equivalent (positive A) (positive (join h D A)) :=
  (offers_equiv_iff h n m wk a (join_native h n a)).mpr (add_lower h (le_join_left h)).symm

def Represents (D T A : Obj β → Prop) :=
  Native1 Mem A ∧ Strong Mem D A ∧ Equivalent T (positive A)

include h in
theorem Represents.unique (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) (a : Represents D X A) (b : Represents D X B) :
    SameDegree A B :=
  (add_lower h a.2.1).symm.trans
    (((offers_equiv_iff h n m wk a.1 b.1).mp (a.2.2.symm.trans h b.2.2)).trans
      (add_lower h b.2.1))

include h in
theorem Represents.join (a : Represents D X A) (b : Represents D Y B) :
    Represents D (Together X Y) (Splitting.join h A B) :=
  ⟨join_native h a.1 b.1, a.2.1.trans (le_join_left h),
    (a.2.2.together h b.2.2).trans h (positive_join_equivalent h _ _).symm⟩

include h in
theorem Represents.union (v : IncreasingFamily V) (w : IncreasingFamily W)
    (a : Represents D (RestrictedPositive A V) B)
    (b : Represents D (RestrictedPositive A W) C) :
    Represents D (RestrictedPositive A (unionFamily h V W)) (Splitting.join h B C) :=
  ⟨(a.join h b).1, (a.join h b).2.1,
    (union_family_equivalent h A v w).trans h (a.join h b).2.2⟩

theorem family_represented (pc : projectum β ≤ sigmaOneCof β) (n : Native1 Mem D)
    (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D)
    (a : Native1 Mem A) (v : IncreasingFamily V) :
    ∃ B, Represents D (RestrictedPositive A V) B ∧ Strong Mem B (join h D A) := by
  let f : Bool → Obj β → Obj β := fun i => if i then fun _ => (ops h).empty else V
  have inc : ∀ i, IncreasingFamily (f i) := by
    rintro (_ | _)
    · exact v
    · exact ⟨(show Native2 Mem (fun b U => Cut (projectum β) b ∧ (ops h).empty = U) from
        .matrix ((Bounded.cut h (projectum_le h) (.coord 0)).conj (.eq (.param _) (.coord 1)))).strict,
        fun _ _ _ _ _ t => t⟩
  have sep : SeparatedOn A (f false) (f true) := fun _ x _ _ _ => (ops h).empty_spec x
  have e (i) : Equivalent (RestrictedPositive A (f i)) (RestrictedPositive A (f i)) :=
    ⟨Offers.refl _, Offers.refl _⟩
  obtain ⟨X, p, eq⟩ := (partition_families_iff h pc a _).mpr ⟨f, inc, sep, e⟩
  have t : Equivalent (positive (X false)) (RestrictedPositive A V) := eq false
  exact ⟨_, ⟨join_native h n (p.native false), le_join_left h,
    t.symm.trans h (positive_add h n m wk (p.native false))⟩,
    (offers_iff h n m wk (p.native false) a).mp (t.1.trans h (v.upper h A))⟩

def SplittingFamilies (h : IsSuccLimit β) (D A : Obj β → Prop) :=
  ∃ V : Bool → Obj β → Obj β, (∀ i, IncreasingFamily (V i)) ∧
    SeparatedOn A (V false) (V true) ∧
    (∀ i, ∃ B, Represents D (RestrictedPositive A (V i)) B ∧ StrictlyBelow B A) ∧
    Represents D (RestrictedPositive A (unionFamily h (V false) (V true))) A

theorem families_of_realizing_partition {Z : Bool → Obj β → Prop} (pc : projectum β ≤ sigmaOneCof β)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D)
    (a : Native1 Mem A) (p : RealizesNontrivialSplitting h A Z) (u : ∀ i, Strong Mem D (Z i)) :
    SplittingFamilies h D A := by
  obtain ⟨V, v, s, e⟩ := p.1.families h pc
  have r (i) : Represents D (RestrictedPositive A (V i)) (Z i) :=
    ⟨p.1.native i, u i, by rw [← e]; exact ⟨Offers.refl _, Offers.refl _⟩⟩
  have b := (u false).trans (p.2.2.1 false).1
  have j := (r false).union h (v false) (v true) (r true)
  have z := p.2.2.2
  exact ⟨V, v, s, fun i => ⟨Z i, r i, p.2.2.1 i⟩, a, b, j.2.2.trans h
    ((offers_equiv_iff h n m wk j.1 a).mpr ((add_lower h j.2.1).trans
      (z.symm.trans (add_lower h b).symm)))⟩

theorem SplittingFamilies.realize (pc : projectum β ≤ sigmaOneCof β)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D)
    (a : Native1 Mem A) (f : SplittingFamilies h D A)
    (modify : ∀ X, Partition A X → ∃ Y, Partition A Y ∧
      ∀ i, SameDegree (Y i) (join h D (X i))) :
    ∃ Y, RealizesNontrivialSplitting h A Y ∧ ∀ i, Strong Mem D (Y i) := by
  obtain ⟨V, v, s, lower, top⟩ := f
  have e (i) : Equivalent (RestrictedPositive A (V i)) (RestrictedPositive A (V i)) :=
    ⟨Offers.refl _, Offers.refl _⟩
  obtain ⟨X, p, eq⟩ := (partition_families_iff h pc a _).mpr ⟨V, v, s, e⟩
  obtain ⟨Y, y, z⟩ := modify _ p
  have up (i) : Strong Mem D (Y i) := (le_join_left h).trans (z i).2
  have r (i) : Represents D (RestrictedPositive A (V i)) (Y i) := by
    have b := ((z i).symm.trans (add_lower h (up i)).symm)
    exact ⟨y.native i, up i, (eq i).symm.trans h
      ((offers_equiv_iff h n m wk (p.native i) (y.native i)).mpr b)⟩
  have j := (r false).union h (v false) (v true) (r true)
  refine ⟨Y, ⟨y, y.native, fun i => ?_, top.unique h n m wk j⟩, up⟩
  obtain ⟨B, b, l, g⟩ := lower i
  have t := (r i).unique h n m wk b
  exact ⟨t.1.trans l, fun q => g (q.trans t.1)⟩

/-- For β∗ ≤ cf_Σ₁(β) < β and A strictly above the half-jump, a β-r.e.
partition of A can realize a nontrivial splitting with both degrees at least
the half-jump exactly when separated increasing families represent strictly
smaller degrees and their union represents the degree of A. -/
theorem exists_partition_realizing_splitting_iff_families
    (pc : projectum β ≤ sigmaOneCof β) (hc : sigmaOneCof β < β)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D)
    (a : Native1 Mem A) (b : StrictlyBelow D A) :
    (∃ X, RealizesNontrivialSplitting h A X ∧ ∀ i, Strong Mem D (X i)) ↔ SplittingFamilies h D A :=
  ⟨fun ⟨_, p, u⟩ => families_of_realizing_partition h pc n m wk a p u, fun t =>
    t.realize h pc n m wk a (fun _ => modify_partition h hc a n m wk b.2)⟩

end OrdinalRecursion.Splitting
