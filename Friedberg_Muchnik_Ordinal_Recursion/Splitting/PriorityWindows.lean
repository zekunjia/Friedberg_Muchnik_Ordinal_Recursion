module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PriorityEvents

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Priority

open High Eval Schedule Approximation

variable (h : IsSuccLimit β) {R E : Obj β → Obj β → Prop} {ℓ : Obj β → Obj β}
  {i j k m n s t q r x y z P U H G : Obj β}

structure Windows (h : IsSuccLimit β) where
  F : ObjRel3 β
  J : Obj β → Obj β → Prop
  Q : ObjRel3 β
  strict : Strict3 Mem F
  total : ∀ k n, Cut (tau β) k → Cut (kappa β) n → ∃! y, F k n y
  stable : ∀ k, Cut (tau β) k → ∃ y, Cut (theta β) y ∧
    ∃ b : StrictCofinalityIndex β, ∀ a ≥ b, F k (obj h a) y
  large : ∀ j, Cut (theta β) j → ∃ k, Cut (tau β) k ∧
    ∃ y, Mem j y ∧ ∃ b : StrictCofinalityIndex β, ∀ a ≥ b, F k (obj h a) y
  listed : ListsLevel (theta β) J
  native : Native3 Mem Q
  test : ∀ j p, J j p ↔ ∃ w, ¬ Q j p w

def Marker (z k : Obj β) :=
  Active h z ∧ snd (data z) = (ops h).empty ∧ key z = k

def Current (H k y : Obj β) :=
  ∃ z, Mem z H ∧ Marker h z k ∧ snd (fst (data z)) = y ∧
    ∀ x, Mem x H → Marker h x k → ¬ Mem (fst z) (fst x)

noncomputable def reset (k y : Obj β) :=
  pair (pair (pair k (ops h).empty) y) (ops h).empty

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c : Γ → Obj β}

theorem bounded_marker (u : Simple v a) (t : Simple v b) :
    Bounded Mem v (fun w => Marker h (a w) (b w)) :=
  (bounded_active h u).conj (((simple_snd (simple_data u)).eq (Term.param (ops h).empty).simple).conj
    ((simple_key u).eq t))

theorem bounded_current (u : Simple v a) (t : Simple v b) (p : Simple v c) :
    Bounded Mem v (fun w => Current h (a w) (b w) (c w)) := by
  have z := (Term.last (v := v)).simple
  have x := (Term.last (v := Bind v)).simple
  have m := u.lift.ball ((bounded_marker h x t.lift.lift).implies
    (((simple_fst z.lift).mem (simple_fst x)).neg))
  exact u.bex ((bounded_marker h z t.lift).conj
    (((simple_snd (simple_fst (simple_data z))).eq p.lift).conj m))

theorem simple_reset (u : Simple v a) (t : Simple v b) :
    Simple v (fun w => reset h (a w) (b w)) :=
  simple_pair (simple_pair (simple_pair u (Term.param (ops h).empty).simple) t)
    (Term.param (ops h).empty).simple

include h in
theorem tau_cap : tau β ≤ β := (Approximation.bound h).trans (cap h)

end Priority
end OrdinalRecursion.Splitting
