module

public import Mathlib.Tactic.Finiteness.Attr
public import Mathlib.Tactic.Push

@[expose] public section

namespace OrdinalRecursion

universe u
variable {α Γ Δ : Type u}

/-- A scope specifies which functions of an assignment `Γ` may occur as variables.
A binder extends the assignment by one element of `α`. -/
abbrev Scope (Γ α : Type u) := (Γ → α) → Prop

inductive Term (v : Scope Γ α) : (Γ → α) → Prop where
  | var {x : Γ → α} (h : v x) : Term v x
  | param (a : α) : Term v (fun _ => a)

inductive Bind (v : Scope Γ α) : Scope (Γ × α) α where
  | last : Bind v Prod.snd
  | prev {x : Γ → α} (h : v x) : Bind v (fun w => x w.1)

def coords (n : Nat) : Scope (Fin n → α) α :=
  fun t => ∃ i : Fin n, t = fun w => w i

/-- Predicates defined by bounded formulas with parameters from `α`.
The atomic formulas use equality and `R`. In `ball`, the bound is a variable or parameter
in the outer scope, and the quantified variable is available in the extended scope. -/
inductive Bounded (R : α → α → Prop) :
    {Γ : Type u} → Scope Γ α → (Γ → Prop) → Prop where
  | eq {Γ : Type u} {v : Scope Γ α} {x y : Γ → α} (hx : Term v x) (hy : Term v y) :
      Bounded R v (fun w => x w = y w)
  | mem {Γ : Type u} {v : Scope Γ α} {x y : Γ → α} (hx : Term v x) (hy : Term v y) :
      Bounded R v (fun w => R (x w) (y w))
  | neg {Γ : Type u} {v : Scope Γ α} {p : Γ → Prop} (hp : Bounded R v p) :
      Bounded R v (fun w => ¬ p w)
  | conj {Γ : Type u} {v : Scope Γ α} {p q : Γ → Prop}
      (hp : Bounded R v p) (hq : Bounded R v q) : Bounded R v (fun w => p w ∧ q w)
  | ball {Γ : Type u} {v : Scope Γ α} {x : Γ → α} {p : Γ × α → Prop}
      (hx : Term v x) (hp : Bounded R (Bind v) p) :
      Bounded R v (fun w => ∀ a, R a (x w) → p (w, a))

/-- A Σ₁ definition consists of zero or more unbounded existential quantifiers
followed by a bounded formula with parameters. -/
inductive SigmaOne (R : α → α → Prop) :
    {Γ : Type u} → Scope Γ α → (Γ → Prop) → Prop where
  | matrix {Γ : Type u} {v : Scope Γ α} {p : Γ → Prop}
      (hp : Bounded R v p) : SigmaOne R v p
  | ex {Γ : Type u} {v : Scope Γ α} {p : Γ × α → Prop}
      (hp : SigmaOne R (Bind v) p) : SigmaOne R v (fun w => ∃ a, p (w, a))

variable {R : α → α → Prop} {v : Scope Γ α} {s : Scope Δ α}
  {x : Γ → α} {p q : Γ → Prop}

theorem Term.lift (h : Term v x) : Term (Bind v) (fun w => x w.1) := by
  cases h with
  | var h => exact .var (.prev h)
  | param a => exact .param a

theorem Term.last : Term (Bind v) Prod.snd := .var .last

theorem Term.coord {n : Nat} (i : Fin n) :
    Term (coords n) (fun w : Fin n → α => w i) := .var ⟨i, rfl⟩

def Subst (v : Scope Γ α) (s : Scope Δ α) (f : Δ → Γ) : Prop :=
  ∀ {t}, v t → Term s (fun w => t (f w))

theorem Term.subst (ht : Term v x) {f : Δ → Γ} (h : Subst v s f) :
    Term s (fun w => x (f w)) := by
  cases ht with
  | var hv => exact h hv
  | param a => exact .param a

theorem Subst.bind {f : Δ → Γ} (h : Subst v s f) :
    Subst (Bind v) (Bind s) (fun w => (f w.1, w.2)) := by
  intro t ht
  cases ht with
  | last => exact .last
  | prev h' => exact (h h').lift

theorem Bounded.subst (hp : Bounded R v p) {f : Δ → Γ} (h : Subst v s f) :
    Bounded R s (fun w => p (f w)) := by
  induction hp generalizing Δ with
  | eq hx hy => exact .eq (hx.subst h) (hy.subst h)
  | mem hx hy => exact .mem (hx.subst h) (hy.subst h)
  | neg _ ih => exact .neg (ih h)
  | conj _ _ ih ik => exact .conj (ih h) (ik h)
  | ball hx _ ih => exact .ball (hx.subst h) (ih h.bind)

theorem SigmaOne.subst (hp : SigmaOne R v p) {f : Δ → Γ} (h : Subst v s f) :
    SigmaOne R s (fun w => p (f w)) := by
  induction hp generalizing Δ with
  | matrix b => exact .matrix (b.subst h)
  | ex _ ih => exact .ex (ih h.bind)

theorem SigmaOne.lift (hp : SigmaOne R v p) :
    SigmaOne R (Bind v) (fun w => p w.1) :=
  hp.subst (f := Prod.fst) (fun ht => Term.var (.prev ht))

theorem Bounded.congr (hp : Bounded R v p) (h : ∀ w, p w ↔ q w) :
    Bounded R v q := (funext fun w => propext (h w) : p = q) ▸ hp

theorem SigmaOne.congr (hp : SigmaOne R v p) (h : ∀ w, p w ↔ q w) :
    SigmaOne R v q := (funext fun w => propext (h w) : p = q) ▸ hp

theorem Bounded.disj (hp : Bounded R v p) (hq : Bounded R v q) :
    Bounded R v (fun w => p w ∨ q w) :=
  (hp.neg.conj hq.neg).neg.congr (by intro w; simp only [not_and_or, not_not])

private theorem conjLeft (hp : Bounded R v p) (hq : SigmaOne R v q) :
    SigmaOne R v (fun w => p w ∧ q w) := by
  induction hq with
  | matrix b => exact .matrix (hp.conj b)
  | ex _ ih =>
    have b := hp.subst (s := Bind _) (f := Prod.fst) (fun ht => Term.var (.prev ht))
    exact (SigmaOne.ex (ih b)).congr <| by
      intro w
      constructor
      · rintro ⟨a, h, g⟩; exact ⟨h, a, g⟩
      · rintro ⟨h, a, g⟩; exact ⟨a, h, g⟩

theorem SigmaOne.conj (hp : SigmaOne R v p) (hq : SigmaOne R v q) :
    SigmaOne R v (fun w => p w ∧ q w) := by
  induction hp with
  | matrix b => exact conjLeft b hq
  | ex _ ih =>
    exact (SigmaOne.ex (ih hq.lift)).congr <| by
      intro w
      constructor
      · rintro ⟨a, h, g⟩; exact ⟨⟨a, h⟩, g⟩
      · rintro ⟨⟨a, h⟩, g⟩; exact ⟨a, h, g⟩

/-- Σ₁ definability over `(α, R)` with parameters from `α` and `n` free coordinates. -/
def Native {n : Nat} (R : α → α → Prop) (p : (Fin n → α) → Prop) : Prop :=
  SigmaOne R (coords n) p

theorem Native.use {n : Nat} {F : (Fin n → α) → Prop} (hf : Native R F)
    {f : Γ → Fin n → α} (h : ∀ i, Term v (fun w => f w i)) :
    SigmaOne R v (fun w => F (f w)) := by
  apply SigmaOne.subst hf
  rintro _ ⟨i, rfl⟩
  exact h i

end OrdinalRecursion
