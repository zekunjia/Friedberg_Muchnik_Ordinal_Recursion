module

public import Friedberg_Muchnik_Ordinal_Recursion.Reducibility.Tables

@[expose] public section

namespace OrdinalRecursion

universe u
variable {α Γ Δ : Type u} {R : α → α → Prop} {v : Scope Γ α}
  {s : Scope Δ α} {p q : Γ → Prop}

private theorem orLeft [Nonempty α] (hp : Bounded R v p) (hq : SigmaOne R v q) :
    SigmaOne R v (fun w => p w ∨ q w) := by
  induction hq with
  | matrix h => exact .matrix (hp.disj h)
  | ex _ ih =>
    have b := hp.subst (s := Bind _) (f := Prod.fst) (fun ht => Term.var (.prev ht))
    apply (SigmaOne.ex (ih b)).congr
    intro w
    constructor
    · rintro ⟨a, g | h⟩
      · exact .inl g
      · exact .inr ⟨a, h⟩
    · rintro (g | ⟨a, h⟩)
      · exact ⟨Classical.arbitrary _, .inl g⟩
      · exact ⟨a, .inr h⟩

theorem SigmaOne.disj [Nonempty α] (hp : SigmaOne R v p) (hq : SigmaOne R v q) :
    SigmaOne R v (fun w => p w ∨ q w) := by
  induction hp with
  | matrix b => exact orLeft b hq
  | ex _ ih =>
    apply (SigmaOne.ex (ih hq.lift)).congr
    intro w
    constructor
    · rintro ⟨a, g | h⟩
      · exact .inl ⟨a, g⟩
      · exact .inr h
    · rintro (⟨a, g⟩ | h)
      · exact ⟨a, .inl g⟩
      · exact ⟨Classical.arbitrary _, .inr h⟩

/-- Prenex Σ₂ definability with parameters. An existential block, possibly empty,
precedes the negation of a Σ₁ formula. This includes Σ₁ predicates by `SigmaOne.strict`. -/
inductive SigmaTwo (R : α → α → Prop) :
    {Γ : Type u} → Scope Γ α → (Γ → Prop) → Prop where
  | rejection {Γ : Type u} {v : Scope Γ α} {p : Γ → Prop}
      (hp : SigmaOne R v p) : SigmaTwo R v (fun w => ¬ p w)
  | ex {Γ : Type u} {v : Scope Γ α} {p : Γ × α → Prop}
      (hp : SigmaTwo R (Bind v) p) : SigmaTwo R v (fun w => ∃ a, p (w, a))

theorem SigmaTwo.subst (hp : SigmaTwo R v p) {f : Δ → Γ} (h : Subst v s f) :
    SigmaTwo R s (fun w => p (f w)) := by
  induction hp generalizing Δ with
  | rejection b => exact .rejection (b.subst h)
  | ex _ ih => exact .ex (ih h.bind)

theorem SigmaTwo.lift (hp : SigmaTwo R v p) :
    SigmaTwo R (Bind v) (fun w => p w.1) :=
  hp.subst (f := Prod.fst) (fun ht => Term.var (.prev ht))

theorem SigmaTwo.congr (hp : SigmaTwo R v p) (h : ∀ w, p w ↔ q w) :
    SigmaTwo R v q := (funext fun w => propext (h w) : p = q) ▸ hp

theorem SigmaOne.strict (hp : SigmaOne R v p) : SigmaTwo R v p := by
  induction hp with
  | matrix b => exact (SigmaTwo.rejection (.matrix b.neg)).congr (fun _ => not_not)
  | ex _ ih => exact .ex ih

private theorem rejection_and [Nonempty α] (hp : SigmaOne R v p) (hq : SigmaTwo R v q) :
    SigmaTwo R v (fun w => ¬ p w ∧ q w) := by
  induction hq with
  | rejection b => exact (SigmaTwo.rejection (hp.disj b)).congr fun _ => not_or
  | ex _ ih =>
    exact (SigmaTwo.ex (ih hp.lift)).congr <| by
      intro w
      constructor
      · rintro ⟨a, h, g⟩; exact ⟨h, a, g⟩
      · rintro ⟨h, a, g⟩; exact ⟨a, h, g⟩

theorem SigmaTwo.conj [Nonempty α] (hp : SigmaTwo R v p) (hq : SigmaTwo R v q) :
    SigmaTwo R v (fun w => p w ∧ q w) := by
  induction hp with
  | rejection b => exact rejection_and b hq
  | ex _ ih =>
    exact (SigmaTwo.ex (ih hq.lift)).congr <| by
      intro w
      constructor
      · rintro ⟨a, h, g⟩; exact ⟨⟨a, h⟩, g⟩
      · rintro ⟨⟨a, h⟩, g⟩; exact ⟨a, h, g⟩

/-- A unary predicate with a prenex Σ₂ definition over `(α, R)` with parameters. -/
def StrictPredicate (R : α → α → Prop) (X : α → Prop) : Prop :=
  SigmaTwo R (coords 1) (fun w => X (w 0))

/-- A binary relation with a prenex Σ₂ definition over `(α, R)` with parameters.
Here “strict” refers to the quantifier form. No order condition is imposed on `E`. -/
def StrictGraph (R : α → α → Prop) (E : α → α → Prop) : Prop :=
  SigmaTwo R (coords 2) (fun w => E (w 0) (w 1))

theorem StrictGraph.apply {E : α → α → Prop} {a b : Γ → α}
    (h : StrictGraph R E) (ha : Term v a) (hb : Term v b) :
    SigmaTwo R v (fun w => E (a w) (b w)) := by
  refine SigmaTwo.subst h (f := fun w => ![a w, b w]) ?_
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · exact ha
  · refine Fin.cases ?_ (fun i => Fin.elim0 i) i
    exact hb

theorem native_table_error [Nonempty α] {X : α → Prop} (pX : Native1 R X)
    (nX : Native1 R (fun x => ¬ X x)) :
    Native2 R (fun D Z => ¬ ∀ x, R x Z ↔ R x D ∧ X x) := by
  have t := @Term.coord α 2
  have d := Bounded.mem (R := R) Term.last (t 0).lift
  have z := Bounded.mem (R := R) Term.last (t 1).lift
  have a := (SigmaOne.matrix (d.conj z.neg)).conj (pX.apply .last)
  have b := (SigmaOne.matrix z).conj ((SigmaOne.matrix d.neg).disj (nX.apply .last))
  refine (a.disj b).ex.congr ?_
  intro w
  constructor
  · rintro ⟨x, ⟨⟨u, g⟩, yes⟩ | ⟨v, no⟩⟩ e
    · exact g ((e x).2 ⟨u, yes⟩)
    · exact no.elim (fun n => n ((e x).1 v).1) (fun n => n ((e x).1 v).2)
  · intro bad
    by_contra neg
    apply bad
    intro x
    constructor
    · intro hx
      exact ⟨Classical.byContradiction fun g => neg ⟨x, .inr ⟨hx, .inl g⟩⟩,
        Classical.byContradiction fun g => neg ⟨x, .inr ⟨hx, .inr g⟩⟩⟩
    · rintro ⟨u, yes⟩
      exact Classical.byContradiction fun g => neg ⟨x, .inl ⟨⟨u, g⟩, yes⟩⟩

end OrdinalRecursion
