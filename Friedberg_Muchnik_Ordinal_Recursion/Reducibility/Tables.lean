module

public import Mathlib.Data.Fin.VecNotation
public import Friedberg_Muchnik_Ordinal_Recursion.Definability.Syntax
public import Friedberg_Muchnik_Ordinal_Recursion.Reducibility.Supports
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

@[expose] public section

namespace OrdinalRecursion

universe u
variable {α Γ : Type u} {R : α → α → Prop} {v : Scope Γ α}

/-- Σ₁ definability of `E` over `(α, R)` with parameters and 1 free variable. -/
def Native1 (R : α → α → Prop) (E : α → Prop) : Prop :=
  Native R (n := 1) (fun x => E (x 0))

theorem Native1.apply {E : α → Prop} {a : Γ → α}
    (h : Native1 R E) (ha : Term v a) :
    SigmaOne R v (fun w => E (a w)) := by
  refine Native.use h (f := fun w => ![a w]) ?_
  intro i
  fin_cases i
  · exact ha

/-- Σ₁ definability of `E` over `(α, R)` with parameters and 2 free variables. -/
def Native2 (R : α → α → Prop) (E : α → α → Prop) : Prop :=
  Native R (n := 2) (fun x => E (x 0) (x 1))

theorem Native2.apply {E : α → α → Prop} {a b : Γ → α}
    (h : Native2 R E) (ha : Term v a) (hb : Term v b) :
    SigmaOne R v (fun w => E (a w) (b w)) := by
  refine Native.use h (f := fun w => ![a w, b w]) ?_
  intro i
  fin_cases i
  · exact ha
  · exact hb

/-- Σ₁ definability of `E` over `(α, R)` with parameters and 3 free variables. -/
def Native3 (R : α → α → Prop) (E : α → α → α → Prop) : Prop :=
  Native R (n := 3) (fun x => E (x 0) (x 1) (x 2))

theorem Native3.apply {E : α → α → α → Prop} {a b c : Γ → α}
    (h : Native3 R E) (ha : Term v a) (hb : Term v b) (hc : Term v c) :
    SigmaOne R v (fun w => E (a w) (b w) (c w)) := by
  refine Native.use h (f := fun w => ![a w, b w, c w]) ?_
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

/-- Σ₁ definability of `E` over `(α, R)` with parameters and 4 free variables. -/
def Native4 (R : α → α → Prop) (E : α → α → α → α → Prop) : Prop :=
  Native R (n := 4) (fun x => E (x 0) (x 1) (x 2) (x 3))

theorem Native4.apply {E : α → α → α → α → Prop} {a b c d : Γ → α}
    (h : Native4 R E) (ha : Term v a) (hb : Term v b) (hc : Term v c) (hd : Term v d) :
    SigmaOne R v (fun w => E (a w) (b w) (c w) (d w)) := by
  refine Native.use h (f := fun w => ![a w, b w, c w, d w]) ?_
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

/-- Σ₁ definability of `E` over `(α, R)` with parameters and 5 free variables. -/
def Native5 (R : α → α → Prop) (E : α → α → α → α → α → Prop) : Prop :=
  Native R (n := 5) (fun x => E (x 0) (x 1) (x 2) (x 3) (x 4))

theorem Native5.apply {E : α → α → α → α → α → Prop} {a b c d e : Γ → α}
    (h : Native5 R E) (ha : Term v a) (hb : Term v b)
    (hc : Term v c) (hd : Term v d) (he : Term v e) :
    SigmaOne R v (fun w => E (a w) (b w) (c w) (d w) (e w)) := by
  refine Native.use h (f := fun w => ![a w, b w, c w, d w, e w]) ?_
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he

/-- A Σ₁ relation witnesses membership in `X` by a pair of supports correct for `Y`. -/
def Test (R : α → α → Prop) (X Y : α → Prop) : Prop :=
  ∃ E, Native3 R E ∧ ∀ x, X x ↔ ∃ U V, E x U V ∧ H R Y U V

/-- Weak reducibility of `X` to `Y` requires tests for membership and nonmembership in `X`
using `Y` as oracle. -/
def Weak (R : α → α → Prop) (X Y : α → Prop) : Prop :=
  Test R X Y ∧ Test R (fun x => ¬ X x) Y

def Separate (R : α → α → Prop) (X Y : α → Prop) : Prop :=
  Test R (fun P => ∀ x, R x P → X x) Y ∧ Test R (fun N => ∀ x, R x N → ¬ X x) Y

/-- Strong reducibility of `X` to `Y` requires a single Σ₁ relation testing the correctness
of every support pair for `X` using support pairs correct for `Y`. -/
def Strong (R : α → α → Prop) (X Y : α → Prop) : Prop :=
  ∃ T, Native4 R T ∧ ∀ P N, H R X P N ↔ Accepts R Y T P N

def Enumerates (R : α → α → Prop) (T : α → α → α → α → α → Prop) : Prop :=
  ∀ E, Native4 R E → ∃ e, ∀ P N U V, E P N U V ↔ T e P N U V

def Universal (R : α → α → Prop) (T : α → α → α → α → α → Prop) : Prop :=
  Native5 R T ∧ Enumerates R T

structure SupportOps (R : α → α → Prop) where
  empty : α
  empty_spec : ∀ x, ¬ R x empty
  singleton : α → α
  singleton_spec : ∀ x y, R x (singleton y) ↔ x = y
  union : α → α → α
  union_spec : ∀ x y z, R x (union y z) ↔ R x y ∨ R x z

end OrdinalRecursion
