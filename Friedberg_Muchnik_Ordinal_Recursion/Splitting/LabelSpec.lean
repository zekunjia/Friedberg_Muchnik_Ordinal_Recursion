module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Graphs
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.Threshold

namespace OrdinalRecursion.Splitting.Report

@[expose] public section

open Order Ordinal

universe u

variable {β : Ordinal.{u}}

structure Labels (h : IsSuccLimit β) where
  Code : Obj β → Prop
  Side : Bool → Obj β → Prop
  key : Obj β → Obj β
  Vote : Obj β → Obj β → Obj β → Prop
  Harm : Obj β → Obj β → Obj β → Prop
  code_bounded : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {b : Γ → Obj β},
    Simple v b → Bounded Mem v (fun w => Code (b w))
  side_bounded : ∀ (s : Bool) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {b : Γ → Obj β},
    Simple v b → Bounded Mem v (fun w => Side s (b w))
  simple_key : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {b : Γ → Obj β},
    Simple v b → Simple v (fun w => key (b w))
  vote_bounded : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {b a n : Γ → Obj β},
    Simple v b → Simple v a → Simple v n → Bounded Mem v (fun w => Vote (b w) (a w) (n w))
  harm_bounded : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {b a n : Γ → Obj β},
    Simple v b → Simple v a → Simple v n → Bounded Mem v (fun w => Harm (b w) (a w) (n w))
  exclusive : ∀ b s, Side s b → ¬ Code b ∧ ¬ Side (!s) b
  correct_code : ∀ j, Cut (theta β) j → ∀ V, StrictGraph Mem V → ∃ r,
    Cut (theta β) r ∧ Code r ∧ key r = j ∧
      ∀ a n, Mem a r → Cut (kappa β) n → (Vote r a n ↔ V a n)
  correct_diag : ∀ s j, Cut (theta β) j → ∀ V R, StrictGraph Mem V → StrictGraph Mem R →
    ∃ b, Cut (theta β) b ∧ Side s b ∧ key b = j ∧ ∀ a n, Mem a b → Cut (kappa β) n →
      (Vote b a n ↔ V a n) ∧ (Harm b a n ↔ R a n)

end
end OrdinalRecursion.Splitting.Report
