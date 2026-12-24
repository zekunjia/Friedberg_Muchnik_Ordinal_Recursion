module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowCover
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.StrictOffers

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  {A : Obj β → Prop} {X : Bool → Obj β → Prop} {C : Obj β}

include h in
theorem Partition.positive_offers (p : Partition A X) (i : Bool) :
    Offers (positive (X i)) (positive A) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have eq : StrictGraph Mem (Eq (α := Obj β)) :=
    (show Native2 Mem Eq from .matrix (.eq (.coord 0) (.coord 1))).strict
  refine ⟨fun P U => P = U ∧ negative (X (!i)) P,
    eq.conj ((strict_negative (p.native (!i))).apply (.coord 0)), fun P => ?_⟩
  constructor
  · exact fun a => ⟨P, ⟨rfl, fun x m => p.excludes i (a x m)⟩, fun x m => p.subset i (a x m)⟩
  · rintro ⟨_, ⟨rfl, g⟩, q⟩ y m
    exact by_contra fun no => g y m (p.other i (q y m) no)

namespace LowCover

include h l in
theorem from_partition (a : Native1 Mem A) (c : positive A C) (p : Partition A X) :
    ∃ D : LowCover A, D.Reserved C ∧ ∀ i,
      Offers (positive (X i)) (D.inner i) ∧ Offers (D.outer i) (positive (X i)) := by
  let _ : Nonempty (Obj β) := ⟨C⟩
  let O := fun i x => X i x ∧ ¬ Mem x C
  let R := fun x => Mem x C
  have n (i) : Native1 Mem (O i) :=
    (p.native i).conj (.matrix (.neg (.mem (.coord 0) (.param C))))
  have r : Native1 Mem R := .matrix (.mem (.coord 0) (.param C))
  have e (x) (m : A x) : O false x ∨ O true x ∨ R x := by
    by_cases b : Mem x C
    · exact .inr (.inr b)
    rcases (p.cover x).mp m with g | g
    · exact .inl ⟨g, b⟩
    · exact .inr (.inl ⟨g, b⟩)
  obtain ⟨D, d, f⟩ := build h l a n r e
  have rem : StrictGraph Mem (fun P U => U = remove P C) :=
    (SigmaOne.matrix ((Term.coord 1).simple.eq
      (simple_remove (Term.coord 0).simple (Term.param C).simple))).strict
  refine ⟨D, ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [Reserved, d, f]
    exact fun _ m => ⟨m, fun b => b.2 m, fun b => b.2 m⟩
  · let F := fun x => X (!i) x ∧ Mem x C
    have nf : Native1 Mem F := (p.native (!i)).conj r
    refine ⟨fun P U => U = remove P C ∧ negative F P,
      rem.conj ((strict_negative nf).apply (.coord 0)), fun P => ?_⟩
    constructor
    · intro m
      refine ⟨remove P C, ⟨rfl, fun x b g => p.excludes i (m x b) g.1⟩, ?_⟩
      rw [inner, d, f]
      refine ⟨fun x b => p.subset i (m x (mem_remove.mp b).1), fun x b g => ?_⟩
      exact g.elim (fun y => p.excludes i (m x (mem_remove.mp b).1) y.1) (mem_remove.mp b).2
    · rintro ⟨_, ⟨rfl, g⟩, t, y⟩ x m
      rw [d, f] at y
      by_cases b : Mem x C
      · exact by_contra fun no => g x m ⟨p.other i (c x b) no, b⟩
      have k := mem_remove.mpr ⟨m, b⟩
      exact by_contra fun no => y x k (.inl ⟨p.other i (t x k) no, b⟩)
  · refine ⟨fun P U => U = remove P C ∧ D.BoundedTail i P,
      rem.conj ((D.strict_tail h l i).apply (.coord 0)), fun P => ?_⟩
    rw [outer, d, f]
    constructor
    · rintro ⟨m, b⟩
      refine ⟨remove P C, ⟨rfl, b⟩, fun x g => ?_⟩
      obtain ⟨k, y⟩ := mem_remove.mp g
      exact ((m x k).2.resolve_right y).1
    · rintro ⟨_, ⟨rfl, g⟩, t⟩
      refine ⟨fun x m => ?_, g⟩
      by_cases b : Mem x C
      · exact ⟨c x b, .inr b⟩
      have k := t x (mem_remove.mpr ⟨m, b⟩)
      exact ⟨p.subset i k, .inl ⟨k, b⟩⟩

end LowCover

end OrdinalRecursion.Splitting
