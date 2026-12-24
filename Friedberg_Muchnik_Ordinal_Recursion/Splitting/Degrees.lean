module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Criteria
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Regular
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Cover
public import Friedberg_Muchnik_Ordinal_Recursion.Results

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

variable {A B C : Obj β → Prop} {X Y : Bool → Obj β → Prop}

theorem SameDegree.symm (e : SameDegree A B) : SameDegree B A := ⟨e.2, e.1⟩

theorem SameDegree.trans (e : SameDegree A B) (f : SameDegree B C) : SameDegree A C :=
  ⟨e.1.trans f.1, f.2.trans e.2⟩

theorem join_mono (h : IsSuccLimit β) (g : ∀ i, Strong Mem (X i) (Y i)) :
    Strong Mem (join h (X false) (X true)) (join h (Y false) (Y true)) :=
  (join_le_iff h).mpr ⟨(g false).trans (le_join_left h), (g true).trans (le_join_right h)⟩

theorem same_join (h : IsSuccLimit β) (g : ∀ i, SameDegree (X i) (Y i)) :
    SameDegree (join h (X false) (X true)) (join h (Y false) (Y true)) :=
  ⟨join_mono h (X := X) (Y := Y) fun i => (g i).1,
    join_mono h (X := Y) (Y := X) fun i => (g i).2⟩

theorem join_factor (h : IsSuccLimit β) (i : Bool) :
    Strong Mem (X i) (join h (X false) (X true)) := by
  cases i
  · exact le_join_left h
  · exact le_join_right h

theorem nontrivialDegreeSplitting_iff (h : IsSuccLimit β) (n : ∀ i, Native1 Mem (X i)) :
    NontrivialDegreeSplitting h A X ↔ SameDegree A (join h (X false) (X true)) ∧
      ∀ i, ¬ Strong Mem (X i) (X (!i)) := by
  refine ⟨fun d => ⟨d.2.2, d.incomparable h⟩, ?_⟩
  rintro ⟨e, inc⟩
  refine ⟨n, fun i => ⟨(join_factor h i).trans e.2, fun b => ?_⟩, e⟩
  have q := (join_factor (X := X) h (!i)).trans (e.2.trans b)
  apply inc (!i)
  rw [Bool.not_not]
  exact q

theorem NontrivialDegreeSplitting.replace (h : IsSuccLimit β) (d : NontrivialDegreeSplitting h A X)
    (e : SameDegree A B) (n : ∀ i, Native1 Mem (Y i)) (f : ∀ i, SameDegree (X i) (Y i)) :
    NontrivialDegreeSplitting h B Y := by
  refine ⟨n, fun i => ⟨?_, ?_⟩, e.symm.trans (d.2.2.trans (same_join h f))⟩
  · exact (f i).2.trans ((d.2.1 i).1.trans e.1)
  · exact fun g => (d.2.1 i).2 (e.1.trans (g.trans (f i).2))

def tagged (h : IsSuccLimit β) (X : Bool → Obj β → Prop) (i : Bool) (z : Obj β) :=
  ∃ x, z = Eval.pair (boolObj h i) x ∧ X i x

theorem tagged_partition (h : IsSuccLimit β) (n : ∀ i, Native1 Mem (X i)) :
    Partition (join h (X false) (X true)) (tagged h X) ∧
      ∀ i, SameDegree (X i) (tagged h X i) := by
  have nt (i : Bool) : Native1 Mem (tagged h X i) := by
    have t := (@Term.coord (Obj β) 1 0).lift
    have e := t.simple.eq (Eval.simple_pair (Term.param (boolObj h i)).simple Term.last.simple)
    exact ((SigmaOne.matrix e).conj ((n i).apply .last)).ex
  refine ⟨⟨nt, fun _ => Iff.rfl, ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · rintro _ ⟨x, rfl, _⟩ ⟨y, e, _⟩
    exact zero_ne_one h (Eval.pair_eq.mp e).1
  · apply strong_of_tag h (boolObj h i)
    intro x
    simp [tagged, Eval.pair_eq]
  · cases i
    · have e : tagged h X false = join h (X false) (fun _ => False) := by
        funext z
        simp [tagged, join, boolObj]
      rw [e]
      exact (join_le_iff h).mpr ⟨Strong.refl _ _, empty_le h⟩
    · have e : tagged h X true = join h (fun _ => False) (X true) := by
        funext z
        simp [tagged, join, boolObj]
      rw [e]
      exact (join_le_iff h).mpr ⟨empty_le h, Strong.refl _ _⟩

theorem NontrivialDegreeSplitting.tagged (h : IsSuccLimit β) (d : NontrivialDegreeSplitting h A X) :
    RealizesNontrivialSplitting h (join h (X false) (X true)) (Splitting.tagged h X) := by
  obtain ⟨p, e⟩ := tagged_partition h d.1
  exact ⟨p, d.replace h d.2.2 p.native e⟩

/-- A degree is join-reducible exactly when some β-r.e. representative
has a β-r.e. partition realizing a nontrivial splitting of that degree. -/
theorem nontrivial_splitting_iff_exists_representative (h : IsSuccLimit β) (A : Obj β → Prop) :
    (∃ X, NontrivialDegreeSplitting h A X) ↔
      ∃ B X, Native1 Mem B ∧ SameDegree A B ∧ RealizesNontrivialSplitting h B X := by
  constructor
  · rintro ⟨X, d⟩
    exact ⟨_, _, join_native h (d.1 false) (d.1 true), d.2.2, d.tagged h⟩
  · rintro ⟨B, X, _, e, _, d⟩
    exact ⟨X, d.replace h e.symm d.1 (fun _ => ⟨Strong.refl _ _, Strong.refl _ _⟩)⟩

/-- At every nonzero limit ordinal some β-r.e. set has a β-r.e. partition
realizing a nontrivial splitting of its degree. -/
theorem exists_partition_realizing_splitting (β : Ordinal.{u}) (h : IsSuccLimit β) :
    ∃ A X, Native1 Mem A ∧ RealizesNontrivialSplitting h A X := by
  obtain ⟨X, n, inc⟩ := strong_incomparability β h
  have d := (nontrivialDegreeSplitting_iff (A := join h (X false) (X true)) h n).mpr
    ⟨⟨Strong.refl _ _, Strong.refl _ _⟩, inc⟩
  exact ⟨_, _, join_native h (n false) (n true), d.tagged h⟩

theorem regular_partition_realizes_iff_incomparable (h : IsSuccLimit β) (hc : sigmaOneCof β = β)
    (r : RegularSet A) (p : Partition A X) :
    RealizesNontrivialSplitting h A X ↔ ∀ i, ¬ Strong Mem (X i) (X (!i)) := by
  have e := (regular_partition h hc p r).2.symm
  exact ⟨fun g => g.2.incomparable h, fun inc =>
    ⟨p, (nontrivialDegreeSplitting_iff h p.native).mpr ⟨e, inc⟩⟩⟩

theorem NontrivialDegreeSplitting.nonzero (h : IsSuccLimit β) (d : NontrivialDegreeSplitting h A X) :
    ¬ Strong Mem A (fun _ => False) :=
  fun z => (d.2.1 false).2 (z.trans (empty_le h))

theorem RealizesNontrivialSplitting.nonrecursive (h : IsSuccLimit β) (hc : sigmaOneCof β = β)
    (f : RealizesNontrivialSplitting h A X) : ¬ Native1 Mem (fun x => ¬ A x) :=
  fun n => f.2.nonzero h ((degree_zero_iff_recursive h ((collection_iff h).mpr hc)).mpr
    ⟨f.1.source_native h, n⟩).1

/-- If β∗ < β and the Σ₁-cofinality of β is β, no β-r.e. partition
of the universal diagonal realizes a nontrivial splitting of its degree. -/
theorem diagonal_no_partition_realizes_splitting (h : IsSuccLimit β) (hc : sigmaOneCof β = β)
    (hp : projectum β < β) : ¬ ∃ X, RealizesNontrivialSplitting h (diagonal h) X := by
  rintro ⟨X, p, d⟩
  exact (diagonal_binary_cover h hc hp p.cover).elim (d.2.1 false).2 (d.2.1 true).2

theorem necessary_of_diagonal_realizes_splitting (h : IsSuccLimit β)
    (s : ∃ X, RealizesNontrivialSplitting h (diagonal h) X) :
      sigmaOneCof β < β ∨ projectum β = β := by
  rcases (sigmaOneCof_le h).eq_or_lt with eq | lt
  · exact .inr ((projectum_le h).eq_or_lt.resolve_right
    (fun hp => diagonal_no_partition_realizes_splitting h eq hp s))
  · exact .inl lt

end OrdinalRecursion.Splitting
