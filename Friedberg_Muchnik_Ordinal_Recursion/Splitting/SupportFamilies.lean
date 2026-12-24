module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PartitionColumns
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanWeak

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}} {A B C D : Obj β → Prop} {X : Bool → Obj β → Prop}

/-- Every subfamily of true questions is covered by a strict Σ₂ subpredicate,
or suffices to answer every true question by sound strict Σ₂ offers. -/
def FamilyDichotomy (G : Obj β → Prop) : Prop :=
  ∀ C : Obj β → Prop, (∀ U, C U → G U) →
    (∃ B, StrictPredicate Mem B ∧ (∀ U, C U → B U) ∧ ∀ U, B U → G U) ∨
    ∃ R, StrictGraph Mem R ∧ (∀ P U, R P U → G U → G P) ∧
      ∀ P, G P → ∃ U, C U ∧ R P U

theorem family_dichotomy {ι : Type*} (K : ι → Obj β → Prop)
    {R : Obj β → Obj β → Prop} (r : StrictGraph Mem R)
    (sound : ∀ P U, R P U → B U → B P)
    (cover : ∀ P, B P → ∃ i, ∀ U, B U → K i U → R P U)
    (localTest : ∀ i, ∃ T, StrictPredicate Mem T ∧
      (∀ U, B U → ¬ K i U → T U) ∧ ∀ U, T U → B U) : FamilyDichotomy B := by
  intro C c
  by_cases p : ∀ i, ∃ U, C U ∧ K i U
  · refine .inr ⟨R, r, sound, fun P y => ?_⟩
    obtain ⟨i, u⟩ := cover _ y
    obtain ⟨U, v, k⟩ := p i
    exact ⟨U, v, u _ (c _ v) k⟩
  · obtain ⟨i, q⟩ := not_forall.mp p
    obtain ⟨T, n, t, u⟩ := localTest i
    exact .inl ⟨T, n, fun U g => t _ (c _ g) (fun k => q ⟨U, g, k⟩), u⟩

theorem FamilyDichotomy.pullback (h : IsSuccLimit β) (d : FamilyDichotomy B)
    {F : Obj β → Obj β → Prop} (f : StrictGraph Mem F)
    (one : ∀ x y z, F x y → F x z → y = z)
    (e : ∀ P, A P ↔ ∃ Q, F P Q ∧ B Q) : FamilyDichotomy A := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  intro C c
  let T Q := ∃ P, C P ∧ F P Q
  have p (x y) (v : A x) (q : F x y) : B y := by
    obtain ⟨z, u, b⟩ := (e _).1 v
    exact one _ _ _ u q ▸ b
  have sub : ∀ Q, T Q → B Q := by
    rintro Q ⟨P, y, g⟩
    exact p _ _ (c _ y) g
  rcases d T sub with ⟨S, n, u, v⟩|⟨R, n, u, v⟩
  · refine .inl ⟨fun x => ∃ y, F x y ∧ S y,
      ((f.apply (Term.coord 0).lift .last).conj (n.apply .last)).ex, ?_, ?_⟩
    · intro x g
      obtain ⟨y, r, _⟩ := (e _).1 (c _ g)
      exact ⟨y, r, u y ⟨x, g, r⟩⟩
    · rintro x ⟨y, g, a⟩
      exact (e x).2 ⟨y, g, v _ a⟩
  · refine .inr ⟨fun x y => ∃ z w, F x z ∧ F y w ∧ R z w, ?_, ?_, ?_⟩
    · have t := @Term.coord (Obj β) 2
      have z := (Term.last (v := coords (α := Obj β) 2)).lift
      exact ((f.apply (t 0).lift.lift z).conj ((f.apply (t 1).lift.lift .last).conj
        (n.apply z .last))).ex.ex
    · rintro x y ⟨z, w, m, g, r⟩ b
      exact (e x).2 ⟨z, m, u z w r (p _ _ b g)⟩
    · intro x b
      obtain ⟨z, m, q⟩ := (e _).1 b
      obtain ⟨w, ⟨y, r, g⟩, a⟩ := v z q
      exact ⟨y, r, z, w, m, g, a⟩

namespace Friedman

variable {A D : Obj height.{u} → Prop} {X : Bool → Obj height.{u} → Prop}

theorem part_dichotomy (d : FamilyDichotomy (positive A))
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal limit) D) (l : StrictlyBelow D A)
    (p : Partition A X) (i : Bool) :
    Strong Mem (X i) D ∨ SameDegree (X i) A := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have c : ∀ U, positive (X i) U → positive A U :=
    fun _ u x g => p.subset i (u x g)
  rcases d (positive (X i)) c with ⟨B, b, f, s⟩|⟨R, r, f, s⟩
  · left
    apply (strong_iff_strict_positive limit n m wk (p.native i)).2
    refine (SigmaTwo.conj b (strict_negative (p.native (!i)))).congr ?_
    intro w
    exact ⟨fun q => (p.positive_iff i _).2 ⟨s _ q.1, q.2⟩,
      fun a => ⟨f _ a, ((p.positive_iff i _).1 a).2⟩⟩
  · have a := strong_join_of_positive limit wk (p.source_native limit) (Y := X i) r
      (fun P => ⟨fun u => (s P u).imp fun _ e => e.symm,
        fun ⟨U, e, g⟩ => f P U e (c _ g)⟩)
    have nz : ¬ Strong Mem (X i) (fun _ => False) :=
      fun low => l.2 (a.trans ((join_le_iff limit).2 ⟨Strong.refl _ _, low.trans (empty_le limit)⟩))
    have dx := recursive_below_nonzero (p.native i) nz n m
    exact .inr ⟨p.le_of_half limit wk l.1 i,
      a.trans ((join_le_iff limit).2 ⟨dx, Strong.refl _ _⟩)⟩

end Friedman
end OrdinalRecursion.Splitting
