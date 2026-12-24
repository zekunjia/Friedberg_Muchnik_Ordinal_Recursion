module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongTime

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace LowLong

open High Eval Schedule

variable {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}

structure Rules (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) where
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
  exclusive : ∀ b s, Side s b → ¬ Code b ∧ ¬ Side (!s) b

  extra : Obj β
  Turn : Obj β → Obj β → Prop
  bounded_turn : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {b n : Γ → Obj β},
    Simple v b → Simple v n → Bounded Mem v (fun w => Turn (b w) (n w))
  code_before : ∀ a b, Valid b → Code b → Mem a (pred b) → ¬ Mem b (pred a)
  turn_unique : ∀ a b n, Valid a → Valid b → Turn a n → Turn b n →
    Mem a (pred b) → Mem b (pred a) → a = b
  cofinal : ∀ b, Valid b → ∀ i n, ∃ m ≥ n, Turn b (obj h m) ∧ turn h l (obj h m) = boolObj h i

def Rules.Before (L : Rules h l) (a b : Obj β) := Mem a (L.pred b) ∧ ¬ Mem b (L.pred a)

variable (L : Rules h l) (V R E I : Obj β → Obj β → Prop)

def Permitted := ∀ a n, V a n → L.Turn a n ∧ (L.Side false a ∨ L.Side true a)

def Trigger (r n : Obj β) :=
  (∀ a, Mem a (L.pred r) → ∀ t, Mem t n → V a t → L.Vote r a t) ∧
    ((¬ ∀ a, Mem a (L.pred r) → V a n → L.Vote r a n) ∨ E (L.key r) n)

noncomputable def opposite (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (n : Obj β) :=
  Long.branch (turn h l n = zeroObj h) (oneObj h) (zeroObj h)

def Reported (r w : Obj β) :=
  ∃ n, Cut (kappa β) n ∧ ∃ m, Cut (kappa β) m ∧
    w = stamp h l n m (opposite h l n) ∧ I n m ∧ Trigger L V E r n

def Accurate := ∀ r w, L.Valid r → L.Code r → Mem r L.extra → Cut (kappa β) w →
  (R r w ↔ Reported L V E I r w)

structure Complete (L : Rules h l) : Prop where
  correct_code : ∀ j, Cut (theta β) j → ∀ V, StrictGraph Mem V → Permitted L V →
    ∃ r, L.Valid r ∧ L.Code r ∧ L.key r = j ∧
      ∀ a n, Mem a (L.pred r) → Cut (kappa β) n → (L.Vote r a n ↔ V a n)
  correct_diag : ∀ s j, Cut (theta β) j → ∀ V R E I, StrictGraph Mem V → StrictGraph Mem R →
    StrictGraph Mem E → StrictGraph Mem I → Permitted L V → Accurate L V R E I →
    ∃ b, L.Valid b ∧ L.Side s b ∧ L.key b = j ∧ ∀ a n, L.Before a b → Cut (kappa β) n →
      (L.Vote b a n ↔ V a n) ∧ (L.Harm b a n ↔ R a n)

theorem Rules.bounded_before {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {p q : Γ → Obj β}
    (a : Simple v p) (b : Simple v q) :
    Bounded Mem v (fun w => L.Before (p w) (q w)) :=
  (a.mem (L.simple_pred b)).conj (b.mem (L.simple_pred a)).neg

end LowLong
end OrdinalRecursion.Splitting
