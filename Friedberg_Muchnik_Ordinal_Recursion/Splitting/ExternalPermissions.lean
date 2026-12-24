module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Permissions

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal

universe u

variable {β : Ordinal.{u}} {A : Obj β → Prop} {O : Bool → Obj β → Prop} {P N : Obj β} {i : Bool}

/-- Colors outside the source set are immaterial. The coloring need not
have a definable graph. -/
def AllowedColoring (A : Obj β → Prop) (O : Bool → Obj β → Prop) (f : Obj β → Bool) :=
  ∀ x, A x → O (f x) x

theorem possible_iff_coloring (c : ∀ x, A x → O false x ∨ O true x) :
    Possible A O i P N ↔ ∃ f, AllowedColoring A O f ∧ H Mem (fun x => A x ∧ f x = i) P N := by
  classical
  constructor
  · intro p
    refine ⟨fun x => if Mem x P ∨ ¬ O (!i) x then i else !i, ?_, ?_, ?_⟩
    · intro x a
      dsimp only
      split
      · next e =>
          rcases e with b|b
          · exact (p.2.1 x b).2
          cases i
          · exact (c x a).resolve_right b
          · exact (c x a).resolve_left b
      next e => exact Classical.byContradiction fun b => e (.inr b)
    · exact fun x m => ⟨(p.2.1 _ m).1, ite_eq_left (.inl m)⟩
    · rintro x m ⟨a, b⟩
      have e : ¬ (Mem x P ∨ ¬ O (!i) x) :=
        fun f => f.elim (fun r => p.1 x r m) (fun r => r (p.2.2 x m a))
      dsimp only at b
      rw [ite_eq_right e] at b
      cases i <;> cases b
  rintro ⟨f, a, p, n⟩
  refine ⟨fun x m t => n x t (p x m), fun x m => ?_, fun x t q => ?_⟩
  · obtain ⟨q, e⟩ := p x m
    exact ⟨q, e ▸ a x q⟩
  · have b : f x ≠ i := fun e => n x t ⟨q, e⟩
    have g : f x = !i := by cases e : f x <;> cases i <;> simp [e] at b ⊢
    exact g ▸ a x q

theorem forced_iff_coloring (c : ∀ x, A x → O false x ∨ O true x) :
    Forced A O i P N ↔ ∀ f, AllowedColoring A O f → H Mem (fun x => A x ∧ f x = i) P N := by
  classical
  constructor
  · rintro ⟨p, n⟩ f a
    refine ⟨fun x m => ⟨(p x m).1, ?_⟩, fun x m h => n x m h.1 (h.2 ▸ a x h.1)⟩
    have b : f x ≠ !i := fun e => (p x m).2 (e ▸ a x (p x m).1)
    cases g : f x <;> cases i <;> simp [g] at b ⊢
  intro t
  have g (j : Bool) : AllowedColoring A O (fun x => if O j x then j else !j) := by
    intro x m
    dsimp only
    split
    · assumption
    next e =>
      cases j
      · exact (c x m).resolve_left e
      · exact (c x m).resolve_right e
  constructor
  · intro x m
    obtain ⟨b, e⟩ := (t _ (g (!i))).1 x m
    refine ⟨b, fun a => ?_⟩
    rw [ite_eq_left a] at e
    cases i <;> cases e
  exact fun x m b a => (t _ (g i)).2 x m ⟨b, ite_eq_left a⟩

end OrdinalRecursion.Splitting
