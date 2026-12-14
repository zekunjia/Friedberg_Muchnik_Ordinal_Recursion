module

public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.InjectionTable
public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Fixed

namespace OrdinalRecursion

@[expose] public section

open Order Ordinal ZFSet Hull

universe u

variable {β : Ordinal.{u}} {H : Set (Obj β)} {n : ℕ}

namespace TestCode

def Pass (e : RudExpr n) (a : Fin n → Obj β) : Prop := (e.evalObj a).val ≠ ∅

def equal (x y : RudExpr n) : RudExpr n := .ifEq x y (.sing x)
def belongs (x y : RudExpr n) : RudExpr n := .ifMem x y (.sing x)
def row (R x y : RudExpr n) : RudExpr n := belongs (.orderedPair x y) R
def neg (p : RudExpr n) : RudExpr n := .ifEmpty p (.sing p)
def both (p q : RudExpr n) : RudExpr n := .ifEmpty (neg p) q
def imp (p q : RudExpr n) : RudExpr n := neg (both p (neg q))
def equiv (p q : RudExpr n) : RudExpr n := both (imp p q) (imp q p)
def allIn (D : RudExpr n) (p : RudExpr (n + 1)) : RudExpr n := neg (.bUnion D (neg p))

variable {p q x y R D : RudExpr n} {g : RudExpr (n + 1)} {a : Fin n → Obj β}

theorem pass_equal : Pass (equal x y) a ↔ x.evalObj a = y.evalObj a := by
  simp only [Pass, equal, RudExpr.evalObj, RudExpr.eval_ifEq_ne, Subtype.mk.injEq]
  exact and_iff_left (RudExpr.eval_sing_ne _ _)

theorem pass_belongs : Pass (belongs x y) a ↔ Mem (x.evalObj a) (y.evalObj a) := by
  simp only [Pass, belongs, RudExpr.evalObj, RudExpr.eval_ifMem_ne, Mem]
  exact and_iff_left (RudExpr.eval_sing_ne _ _)

theorem pass_row : Pass (row R x y) a ↔ RowAt (R.evalObj a) (x.evalObj a) (y.evalObj a) := by
  rw [row, pass_belongs]
  simp only [RowAt, Mem, Eval.pair_val, RudExpr.evalObj, RudExpr.eval_orderedPair]

theorem pass_neg : Pass (neg p) a ↔ ¬ Pass p a := by
  simp only [Pass, neg, RudExpr.evalObj, RudExpr.eval_ifEmpty_ne, RudExpr.eval_sing_ne,
    and_true, ne_eq, not_not, not_false_eq_true]

theorem pass_both : Pass (both p q) a ↔ Pass p a ∧ Pass q a := by
  rw [both, Pass, RudExpr.evalObj, RudExpr.eval_ifEmpty_ne]
  have e : ¬ Pass (neg p) a ↔ Pass p a := (not_congr pass_neg).trans not_not
  exact and_congr (not_not.symm.trans e) Iff.rfl

theorem pass_imp : Pass (imp p q) a ↔ (Pass p a → Pass q a) := by
  rw [imp, pass_neg, pass_both, pass_neg, not_and_not_right]

theorem pass_equiv : Pass (equiv p q) a ↔ (Pass p a ↔ Pass q a) := by
  rw [equiv, pass_both, pass_imp, pass_imp]
  exact iff_iff_implies_and_implies.symm

theorem pass_exists : Pass (.bUnion D g) a ↔
    ∃ z, Mem z (D.evalObj a) ∧ Pass g (Fin.cons z a) := by
  have ne (z : Obj β) : z.val ≠ ∅ ↔ ∃ x, Mem x z := by
    constructor
    · intro t
      obtain ⟨x, hx⟩ := not_forall.mp (mt (eq_empty _).mpr t)
      exact ⟨objOfMem (y := z) (not_not.mp hx), not_not.mp hx⟩
    · rintro ⟨x, hx⟩ he
      exact notMem_empty _ (he ▸ (show x.val ∈ z.val from hx))
  simp only [Pass, ne, RudExpr.mem_evalObj_bUnion]
  constructor
  · rintro ⟨x, z, hz, hx⟩
    exact ⟨z, hz, x, hx⟩
  · rintro ⟨z, hz, x, hx⟩
    exact ⟨x, z, hz, hx⟩

theorem pass_all : Pass (allIn D g) a ↔
    ∀ z, Mem z (D.evalObj a) → Pass g (Fin.cons z a) := by
  simp only [allIn, pass_neg, pass_exists, not_exists, not_and, not_not]

theorem eval_var {i : Fin n} : (RudExpr.var i).evalObj a = a i := rfl

def injection : RudExpr 3 :=
  both (allIn (.var 1) (.bUnion (.var 3) (row (.var 2) (.var 1) (.var 0))))
    (allIn (.var 1) (allIn (.var 2) (allIn (.var 4) (allIn (.var 5)
      (imp (row (.var 4) (.var 3) (.var 1)) (imp (row (.var 4) (.var 2) (.var 0))
        (equiv (equal (.var 3) (.var 2)) (equal (.var 1) (.var 0)))))))))

theorem pass_injection (a : Fin 3 → Obj β) :
    Pass injection a ↔ InjectionTable (a 1) (a 2) (a 0) := by
  simp only [injection, pass_both, pass_all, pass_exists, pass_row, pass_imp, pass_equiv,
    pass_equal, eval_var]
  rfl

theorem collapse_iff (h : IsSuccLimit β) (hd : Hull H) (e : RudExpr n) (a : Fin n → H) :
    Pass e (fun i => (a i).val) ↔ Pass e (fun i => hd.imageObj h (a i)) :=
  MatrixTest.collapse_test hd e a

end TestCode

namespace Hull

open TestCode

theorem reflect_injection (hd : Hull H) {D C : Obj β} (d : D ∈ H) (c : C ∈ H)
    (q : ∃ T, InjectionTable D C T) : ∃ T ∈ H, InjectionTable D C T := by
  let a : Fin 2 → Obj β := ![D, C]
  have ha (i : Fin 2) : a i ∈ H := Fin.cases d (fun j => Fin.cases c (fun k => Fin.elim0 k) j) i
  have test (x : Obj β) : Pass injection (Fin.cons x a) ↔ InjectionTable D C x :=
    pass_injection _
  obtain ⟨T, ht⟩ := q
  obtain ⟨z, hz, p⟩ := hd.witness injection a ha ⟨T, (test T).mpr ht⟩
  exact ⟨z, hz, (test z).mp p⟩

theorem collapse_injection (h : IsSuccLimit β) (hd : Hull H) (D C T : H) :
    InjectionTable D.val C.val T.val ↔
      InjectionTable (hd.imageObj h D) (hd.imageObj h C) (hd.imageObj h T) := by
  have he := TestCode.collapse_iff h hd injection ![T, D, C]
  rw [pass_injection, pass_injection] at he
  exact he

end Hull

end
end OrdinalRecursion
