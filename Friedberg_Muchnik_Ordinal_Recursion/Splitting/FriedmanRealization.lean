module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RealizationReverse

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

universe u
variable {F : Obj height.{u} → Prop}

/-- At the Friedman ordinal, the successful questions for a matrix and
the positive tests for an enumerable subset of the projectum translate
into each other by single-valued strict Σ₂ relations. The forward map is
defined on every valid question. The reverse map is defined on every
positive test that holds, and all its values are valid questions. -/
theorem Matrix.translations (f : Matrix F) :
    ∃ A : Obj height.{u} → Prop, Native1 Mem A ∧ (∀ x, A x → Cut alpha x) ∧
      ∃ S T, StrictGraph Mem S ∧ StrictGraph Mem T ∧
        (∀ P, Valid P → ∃! U, S P U) ∧ (∀ P U, S P U → Valid P) ∧
        (∀ U P Q, T U P → T U Q → P = Q) ∧ (∀ U P, T U P → Valid P) ∧
        (∀ P, Success F P ↔ ∃ U, S P U ∧ positive A U) ∧
        (∀ U, positive A U ↔ ∃ P, T U P ∧ Success F P) := by
  obtain ⟨d⟩ := Coding.machine f
  refine ⟨d.A₀,d.solution.native _,fun x h => ((d.account _).mp h).1,
    d.Forward,d.Reverse,d.forward_strict,d.reverse_strict,fun _ => d.forward_total,?_,
    fun _ _ _ => d.reverse_single,?_,d.forward_result,d.reverse_result⟩
  · intro P U h
    obtain ⟨n,a,_⟩ := d.forward_iff.mp h
    exact Coding.fits_iff.mpr ⟨n,a⟩
  · intro U P h
    obtain ⟨_,n,_,_,_,t⟩ := d.reverse_iff.mp h
    refine Coding.fits_iff.mpr ⟨n,fun x m => ?_⟩
    have a := ((t.2 x).mp m).1
    rw [Coding.Machine.B,Coding.date_pack] at a
    exact a

theorem Matrix.realize (f : Matrix F) :
    ∃ A, Realizes F A ∧ ∀ x, A x → Cut alpha x := by
  obtain ⟨A,n,c,S,T,s,t,_,_,_,_,p,q⟩ := f.translations
  exact ⟨A,⟨n,⟨S,s,p⟩,⟨T,t,q⟩⟩,c⟩

end
end OrdinalRecursion.Splitting.Friedman
