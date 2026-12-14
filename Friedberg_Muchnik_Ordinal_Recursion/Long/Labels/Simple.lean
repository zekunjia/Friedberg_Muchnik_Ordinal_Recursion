module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Parameters
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Long.Labels

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β} (t : Labels h l ρ)
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {y b i a u w : Γ → Obj β}

theorem simple_spec (hy : Simple v y) (hb : Simple v b) (hi : Simple v i)
    (ha : Simple v a) (hu : Simple v u) (hw : Simple v w) :
    Bounded Mem v (fun x => t.Spec (y x) (b x) (i x) (a x) (u x) (w x)) := by
  have c := @Term.coord (Obj β) 6
  refine (t.bounded (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)).subst_simple
    (f := fun x => ![y x, b x, i x, a x, u x, w x]) ?_
  rintro _ ⟨j, rfl⟩
  fin_cases j
  · exact hy
  · exact hb
  · exact hi
  · exact ha
  · exact hu
  · exact hw

end
end OrdinalRecursion.Long.Labels
