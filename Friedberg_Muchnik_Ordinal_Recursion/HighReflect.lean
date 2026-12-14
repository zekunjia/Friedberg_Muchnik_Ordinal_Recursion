module

public import Friedberg_Muchnik_Ordinal_Recursion.CheckingCut
public import Friedberg_Muchnik_Ordinal_Recursion.CheckingValue
public import Friedberg_Muchnik_Ordinal_Recursion.HighClosure

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet Hull MatrixTest

universe u
variable {β μ δ : Ordinal.{u}} {n : ℕ}

namespace MatrixTest

private def pairTest (e : RudExpr (n + 3)) : RudExpr (n + 2) :=
  .overPairs (.sing (.var 0)) (.comp e (args (.var 0) (.var 3) (.var 1)
    (fun i => .var i.succ.succ.succ.succ)))

private theorem test (e : RudExpr (n + 3)) (a : Fin n → Obj β) (x t : Obj β) :
    ((pairTest e).evalObj (Fin.cons t (Fin.cons x a))).val ≠ ∅ ↔
      ∃ y z, t = Eval.pair y z ∧ (e.evalObj (args z x y a)).val ≠ ∅ := by
  let w : Fin (n + 2) → Obj β := Fin.cons t (Fin.cons x a)
  let v : Fin (n + 2) → ZFSet.{u} := fun i => (w i).val
  let subst : Fin (n + 3) → RudExpr (n + 4) := args (.var 0) (.var 3) (.var 1)
    (fun i => .var i.succ.succ.succ.succ)
  have hv (y z : Obj β) :
      (fun i => (subst i).eval (Fin.cons z.val (Fin.cons y.val v))) =
        fun i => (args z x y a i).val := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    refine Fin.cases rfl (fun k => ?_) j
    refine Fin.cases rfl (fun i => ?_) k
    simp only [args, subst, Fin.cons_succ, RudExpr.eval, v, w]
  change (RudExpr.overPairs (.sing (.var 0)) (.comp e subst)).eval v ≠ ∅ ↔ _
  simp only [ne_eq, eq_empty, RudExpr.mem_overPairs, RudExpr.eval_sing, mem_singleton,
    RudExpr.eval, not_forall, not_not]
  constructor
  · rintro ⟨r, b, c, eq, hr⟩
    have ht : ZFSet.pair b c ∈ S β := eq.symm ▸ t.property
    have pair : ({b, c} : ZFSet) ∈ S β := (S_transitive β).mem_trans (mem_pair.mpr (.inr rfl)) ht
    let y : Obj β := ⟨b, (S_transitive β).mem_trans (mem_pair.mpr (.inl rfl)) pair⟩
    let z : Obj β := ⟨c, (S_transitive β).mem_trans (mem_pair.mpr (.inr rfl)) pair⟩
    refine ⟨y, z, Subtype.ext eq.symm, r, ?_⟩
    change r ∈ e.eval (fun i => (args z x y a i).val)
    rw [← hv]
    exact hr
  · rintro ⟨y, z, eq, r, hr⟩
    refine ⟨r, y.val, z.val, congrArg Subtype.val eq.symm, ?_⟩
    rw [hv]
    exact hr

end MatrixTest

theorem Native2.reflection (h : IsSuccLimit β)
    {P : Obj β → Obj β → Prop} (nP : Native2 Mem P) :
    ∃ (m : ℕ) (a : Fin m → Obj β), ∀ H : Set (Obj β), Hull H →
      (∀ i, a i ∈ H) → ∀ x ∈ H, (∃ y, P x y) → ∃ y ∈ H, P x y := by
  obtain ⟨m, e, a, rfl⟩ := represent h nP
  refine ⟨m, a, ?_⟩
  rintro H hd ha x hx ⟨y, z, hz⟩
  let b : Fin (m + 1) → Obj β := Fin.cons x a
  have hb (i : Fin (m + 1)) : b i ∈ H := Fin.cases hx ha i
  obtain ⟨t, ht, q⟩ := hd.witness (pairTest e) b hb
    ⟨Eval.pair y z, (test e a x _).mpr ⟨y, z, rfl, hz⟩⟩
  obtain ⟨v, w, rfl, ok⟩ := (test e a x t).mp q
  exact ⟨v, (hd.basis.unpair ht).1, w, ok⟩

end OrdinalRecursion

end
