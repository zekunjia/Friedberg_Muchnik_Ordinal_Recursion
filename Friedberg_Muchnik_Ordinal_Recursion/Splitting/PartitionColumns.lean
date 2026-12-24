module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.StrictOffers
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Partition

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Eval

universe u
variable {β : Ordinal.{u}} {A B D : Obj β → Prop}
  {X Y : Bool → Obj β → Prop}

theorem Partition.positive_iff (p : Partition A X) (i : Bool) (P : Obj β) :
    positive (X i) P ↔ positive A P ∧ negative (X (!i)) P := by
  refine ⟨fun g => ⟨fun x m => p.subset i (g x m), fun x m => p.excludes i (g x m)⟩, ?_⟩
  rintro ⟨g, k⟩ x m
  exact Classical.byContradiction fun no => k x m (p.other i (g x m) no)

theorem Partition.offers (h : IsSuccLimit β) (p : Partition A X) (i : Bool) :
    Offers (positive (X i)) (positive A) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have q := strict_negative (p.native (!i))
  refine ⟨fun P U => negative (X (!i)) P ∧ P = U, (q.apply (.coord 0)).conj
    (SigmaOne.matrix (.eq (.coord 0) (.coord 1))).strict, fun P => ?_⟩
  exact (p.positive_iff i P).trans ⟨fun ⟨g, k⟩ => ⟨P, ⟨k, rfl⟩, g⟩,
    fun ⟨U, ⟨k, e⟩, g⟩ => ⟨e.symm ▸ g, k⟩⟩

theorem Partition.le_join (h : IsSuccLimit β) (w : Weak Mem (diagonal h) D)
    (p : Partition A X) (i : Bool) : Strong Mem (X i) (join h D A) := by
  obtain ⟨S, s, r⟩ := p.offers h i
  exact strong_join_of_positive h w (p.native i) s r

theorem Partition.le_of_half (h : IsSuccLimit β) (w : Weak Mem (diagonal h) D)
    (p : Partition A X) (d : Strong Mem D A) (i : Bool) : Strong Mem (X i) A :=
  (p.le_join h w i).trans ((join_le_iff h).2 ⟨d, Strong.refl _ _⟩)

theorem Partition.sum (h : IsSuccLimit β) (p : Partition A X) (q : Partition B Y) :
    Partition (join h A B) (fun i => join h (X i) (Y i)) := by
  refine ⟨fun i => join_native h (p.native i) (q.native i), fun z => ?_, ?_⟩
  · constructor
    · rintro (⟨x, rfl, m⟩|⟨x, rfl, m⟩)
      · exact ((p.cover x).1 m).imp ((join_zero h _).2) ((join_zero h _).2)
      · exact ((q.cover x).1 m).imp ((join_one h _).2) ((join_one h _).2)
    · rintro ((⟨x, rfl, m⟩|⟨x, rfl, m⟩)|(⟨x, rfl, m⟩|⟨x, rfl, m⟩))
      · exact (join_zero h _).2 (p.subset false m)
      · exact (join_one h _).2 (q.subset false m)
      · exact (join_zero h _).2 (p.subset true m)
      · exact (join_one h _).2 (q.subset true m)
  · rintro _ (⟨x, rfl, m⟩|⟨x, rfl, m⟩) y
    · exact p.disjoint _ m ((join_zero h _).1 y)
    · exact q.disjoint _ m ((join_one h _).1 y)

theorem Partition.columns (h : IsSuccLimit β) (p : Partition (join h A B) X) :
    ∃ Y Z, Partition A Y ∧ Partition B Z ∧ ∀ i, X i = join h (Y i) (Z i) := by
  let col k i x := X i (pair k x)
  have c (k) (U : Obj β → Prop) (t : ∀ x, join h A B (pair k x) ↔ U x) :
      Partition U (col k) := by
    refine ⟨fun i => ?_, fun x => (t x).symm.trans (p.cover _), fun x => p.disjoint _⟩
    exact (p.native i).at_pair.apply (.param k) (.coord 0)
  refine ⟨_, _, c (zeroObj h) A (join_zero h), c (oneObj h) B (join_one h), ?_⟩
  intro i
  funext z
  apply propext
  constructor
  · intro m
    rcases p.subset i m with ⟨x, rfl, _⟩|⟨x, rfl, _⟩
    · exact .inl ⟨x, rfl, m⟩
    · exact .inr ⟨x, rfl, m⟩
  · rintro (⟨x, rfl, m⟩|⟨x, rfl, m⟩) <;> exact m

end OrdinalRecursion.Splitting
