module

public import Friedberg_Muchnik_Ordinal_Recursion.ComparisonTags
public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal
public import Friedberg_Muchnik_Ordinal_Recursion.HighSolution

namespace OrdinalRecursion

@[expose] public section

open Order Ordinal

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β)

def WeakAlternative : Prop :=
  ∀ A : Obj β → Prop, Native1 Mem A →
    Strong Mem A (fun _ => False) ∨ Weak Mem (universalSet h) A

def WeakComparable (β : Ordinal.{u}) : Prop :=
  ∀ A B : Obj β → Prop, Native1 Mem A → Native1 Mem B → Weak Mem A B ∨ Weak Mem B A

include h

theorem strong_empty_oracle (B : Obj β → Prop) : Strong Mem (fun _ => False) B := by
  let z := (ops h).empty
  have empty (x : Obj β) : ¬Mem x z := (ops h).empty_spec x
  refine ⟨fun P _ U V => (∀ x, Mem x P → Mem x z) ∧ U = z ∧ V = z, ?_, ?_⟩
  · exact .matrix (.conj (.ball (.coord 0) (.mem .last (.param z)))
      (.conj (.eq (.coord 2) (.param z)) (.eq (.coord 3) (.param z))))
  · intro P N
    constructor
    · intro a
      exact ⟨z, z, ⟨fun x hx => (a.1 x hx).elim, rfl, rfl⟩,
        fun x hx => (empty x hx).elim, fun x hx => (empty x hx).elim⟩
    · rintro ⟨_, _, ⟨p, _, _⟩, _⟩
      exact ⟨fun x hx => empty x (p x hx), fun _ _ => id⟩

theorem WeakAlternative.comparable (alt : WeakAlternative h) : WeakComparable β := by
  intro A B a b
  rcases alt A a with trivialCase | completeCase
  · exact .inl ((trivialCase.trans (strong_empty_oracle h B)).weak (ops h))
  · exact .inr (weak_of_universalSet h b completeCase)

theorem weak_incomparable_of_not_cof_below (outside : ¬ CofBelow β) :
    ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      ∀ i, ¬ Weak Mem (A i) (A (!i)) := by
  obtain ⟨A, n, f⟩ : ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      ∀ i, ¬ Test Mem (fun x => ¬A i x) (A (!i)) := by
    rcases le_or_gt (projectum β) (c β) with hi | small
    · exact no_negative_tests_high h hi
    have regular := (d_le h).eq_or_lt.resolve_right fun lt => outside ⟨small, lt⟩
    exact no_negative_tests_regular h small regular
  exact ⟨A, n, fun i w => f i w.2⟩

theorem WeakComparable.cof_below (all : WeakComparable β) : CofBelow β := by
  by_contra outside
  obtain ⟨A, n, f⟩ := weak_incomparable_of_not_cof_below h outside
  exact (all (A false) (A true) (n false) (n true)).elim (f false) (f true)

theorem weak_comparison (alt : WeakAlternative h) : WeakComparable β ∧ CofBelow β :=
  ⟨alt.comparable h, (alt.comparable h).cof_below h⟩

end

end OrdinalRecursion
