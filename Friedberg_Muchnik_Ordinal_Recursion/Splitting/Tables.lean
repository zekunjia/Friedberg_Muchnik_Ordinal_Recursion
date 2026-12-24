module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Graphs
import Mathlib.Tactic.FinCases

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

abbrev Question (β : Ordinal.{u}) := Obj β → Obj β → Prop
abbrev Four (β : Ordinal.{u}) := Obj β → Obj β → Obj β → Obj β → Prop

def Native6 (R : Obj β → Obj β → Four β) : Prop :=
  Native Mem (n := 6) (fun w => R (w 0) (w 1) (w 2) (w 3) (w 4) (w 5))

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {R : Obj β → Obj β → Four β} {a b c d e f : Γ → Obj β}

theorem Native6.on_simple (r : Native6 R) (ha : Simple v a) (hb : Simple v b)
    (hc : Simple v c) (hd : Simple v d) (he : Simple v e) (hf : Simple v f) :
    SigmaOne Mem v (fun w => R (a w) (b w) (c w) (d w) (e w) (f w)) := by
  refine SigmaOne.subst_simple r (f := fun w => ![a w, b w, c w, d w, e w, f w]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf

theorem Native6.apply (r : Native6 R) (ha : Term v a) (hb : Term v b) (hc : Term v c)
    (hd : Term v d) (he : Term v e) (hf : Term v f) :
    SigmaOne Mem v (fun w => R (a w) (b w) (c w) (d w) (e w) (f w)) :=
  r.on_simple ha.simple hb.simple hc.simple hd.simple he.simple hf.simple

end

end OrdinalRecursion.Splitting
