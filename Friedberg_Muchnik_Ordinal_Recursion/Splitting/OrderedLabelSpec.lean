module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LabelSpec
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TameStages
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Box

@[expose] public section

namespace OrdinalRecursion.Splitting.Report

open Order Ordinal

universe u
variable {β : Ordinal.{u}}

structure OrderData (h : IsSuccLimit β) where
  Valid : Obj β → Prop
  pred : Obj β → Obj β
  Code : Obj β → Prop
  Side : Bool → Obj β → Prop
  key : Obj β → Obj β
  Vote : Obj β → Obj β → Obj β → Prop
  Harm : Obj β → Obj β → Obj β → Prop
  valid_bounded : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {b : Γ → Obj β},
    Simple v b → Bounded Mem v (fun w => Valid (b w))
  simple_pred : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {b : Γ → Obj β},
    Simple v b → Simple v (fun w => pred (b w))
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
  compare : ∀ a b, Valid a → Valid b → Mem a (pred b) ∨ a = b ∨ Mem b (pred a)
  earlier : ∀ a b, Valid b → Mem a (pred b) → Valid a
  trans : ∀ a b c, Valid c → Mem a (pred b) → Mem b (pred c) → Mem a (pred c)
  least : ∀ b, Valid b → ∀ P : Obj β → Prop, (∃ a, Mem a (pred b) ∧ P a) →
    ∃ a, Mem a (pred b) ∧ P a ∧ ∀ z, Mem z (pred a) → ¬ P z
  exclusive : ∀ b s, Side s b → ¬ Code b ∧ ¬ Side (!s) b

structure OrderedLabels (h : IsSuccLimit β) extends OrderData h where
  correct_code : ∀ j, Cut (theta β) j → ∀ V, StrictGraph Mem V → ∃ r,
    Valid r ∧ Code r ∧ key r = j ∧
      ∀ a n, Mem a (pred r) → Cut (kappa β) n → (Vote r a n ↔ V a n)
  correct_diag : ∀ s j, Cut (theta β) j → ∀ V R, StrictGraph Mem V → StrictGraph Mem R →
    ∃ b, Valid b ∧ Side s b ∧ key b = j ∧ ∀ a n, Mem a (pred b) → Cut (kappa β) n →
      (Vote b a n ↔ V a n) ∧ (Harm b a n ↔ R a n)

noncomputable def Labels.ordered {h : IsSuccLimit β} (l : Labels h) : OrderedLabels h where
  Valid := Cut (theta β)
  pred := id
  Code := l.Code
  Side := l.Side
  key := l.key
  Vote := l.Vote
  Harm := l.Harm
  valid_bounded := Long.simple_cut h ((theta_le h (names h)).trans (projectum_le h))
  simple_pred := fun p => p
  code_bounded := l.code_bounded
  side_bounded := l.side_bounded
  simple_key := l.simple_key
  vote_bounded := l.vote_bounded
  harm_bounded := l.harm_bounded
  compare := fun _ _ => Tame.compare
  earlier := fun _ _ v => v.of_mem
  trans := fun _ _ _ v u m => ((ZFSet.isOrdinal_toZFSet _).mem v).isTransitive.mem_trans u m
  least := by
    intro b v P e
    obtain ⟨a, ⟨m, p⟩, q⟩ := (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf).has_min
      {a | Mem a b ∧ P a} e
    exact ⟨a, m, p, fun z y k =>
      q z ⟨((ZFSet.isOrdinal_toZFSet _).mem v).isTransitive.mem_trans y m, k⟩ y⟩
  exclusive := l.exclusive
  correct_code := l.correct_code
  correct_diag := l.correct_diag

end OrdinalRecursion.Splitting.Report
