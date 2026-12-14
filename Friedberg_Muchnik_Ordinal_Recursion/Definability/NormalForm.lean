module

public import Friedberg_Muchnik_Ordinal_Recursion.Definability.Strict
public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Choice

namespace OrdinalRecursion

@[expose] public section

open Order Ordinal

universe u

section General

variable {α Γ : Type u} {R : α → α → Prop} {v : Scope Γ α}
    {p q : Γ → Prop}

theorem StrictPredicate.apply {P : α → Prop} (h : StrictPredicate R P)
    {x : Γ → α} (hx : Term v x) : SigmaTwo R v (fun w => P (x w)) := by
  refine SigmaTwo.subst h (f := fun w => ![x w]) ?_
  rintro _ ⟨i, rfl⟩
  have he : i = 0 := Subsingleton.elim _ _
  subst i
  exact hx

private theorem rejection_or [Nonempty α] (hp : SigmaOne R v p) (hq : SigmaTwo R v q) :
    SigmaTwo R v (fun w => ¬p w ∨ q w) := by
  induction hq with
  | rejection b =>
    apply (SigmaTwo.rejection (hp.conj b)).congr
    intro w
    exact not_and_or
  | ex _ ih =>
    apply (SigmaTwo.ex (ih hp.lift)).congr
    intro w
    constructor
    · rintro ⟨a, t | t⟩
      · exact .inl t
      · exact .inr ⟨a, t⟩
    · rintro (t | ⟨a, t⟩)
      · exact ⟨Classical.arbitrary _, .inl t⟩
      · exact ⟨a, .inr t⟩

theorem SigmaTwo.disj [Nonempty α] (hp : SigmaTwo R v p) (hq : SigmaTwo R v q) :
    SigmaTwo R v (fun w => p w ∨ q w) := by
  induction hp with
  | rejection b => exact rejection_or b hq
  | ex _ ih =>
    apply (SigmaTwo.ex (ih hq.lift)).congr
    intro w
    constructor
    · rintro ⟨a, t | t⟩
      · exact .inl ⟨a, t⟩
      · exact .inr t
    · rintro (⟨a, t⟩ | t)
      · exact ⟨a, .inl t⟩
      · exact ⟨Classical.arbitrary _, .inr t⟩

end General

variable {β : Ordinal.{u}} {Γ Δ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {s : Scope Δ (Obj β)} {f : Δ → Γ}

theorem SigmaTwo.subst_simple {p : Γ → Prop} (hp : SigmaTwo Mem v p)
    (hf : SimpleSubst v s f) : SigmaTwo Mem s (fun w => p (f w)) := by
  induction hp generalizing Δ with
  | rejection b => exact .rejection (b.subst_simple hf)
  | ex _ ih => exact .ex (ih hf.bind)

theorem Bounded.pair_format {x : Γ → Obj β} (hx : Term v x) :
    Bounded Mem v (fun w => ∃ a b, Eval.pair a b = x w) := by
  have t := Term.last (v := Bind v)
  have p := OrderCode.paired_bounded (.eq t t)
  apply (p.subst (s := v) (f := fun w => (w, x w)) ?_).congr
  · intro w
    simp only [OrderCode.Paired, and_true]
  · intro _ ht
    cases ht with
    | last => exact hx
    | prev h => exact .var h

theorem SigmaOne.pair_rejection (h : IsSuccLimit β)
    {q : (Γ × Obj β) × Obj β → Prop} (hq : SigmaOne Mem (Bind (Bind v)) q) :
    SigmaOne Mem (Bind v) (fun w => ¬ ∃ a b, Eval.pair a b = w.2 ∧ ¬ q ((w.1, a), b)) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have t := Term.last (v := v)
  have a := Term.last (v := Bind v)
  have n := hq.subst (Subst.bind (Subst.bind
    (show Subst v (Bind v) Prod.fst from fun ht => .var (.prev ht))))
  have he := (Eval.simple_pair a.lift.simple Term.last.simple).eq t.lift.lift.simple
  apply ((SigmaOne.matrix (Bounded.pair_format t).neg).disj
    ((SigmaOne.matrix he).conj n).ex.ex).congr
  intro w
  constructor
  · rintro (bad | ⟨x, y, e, err⟩) ⟨u, z, eq, no⟩
    · exact bad ⟨_, _, eq⟩
    · obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp (e.trans eq.symm)
      exact no err
  · intro bad
    by_cases g : ∃ a b, Eval.pair a b = w.2
    · obtain ⟨x, y, e⟩ := g
      exact .inr ⟨x, y, e, not_not.mp fun no => bad ⟨x, y, e, no⟩⟩
    · exact .inl g

theorem SigmaTwo.packed (h : IsSuccLimit β) {p : Γ → Prop} (hp : SigmaTwo Mem v p) :
    ∃ q : Γ × Obj β → Prop, SigmaOne Mem (Bind v) q ∧ ∀ w, p w ↔ ∃ z, ¬ q (w, z) := by
  induction hp with
  | rejection b =>
    refine ⟨_, b.lift, fun w => ?_⟩
    exact ⟨fun a => ⟨(ops h).empty, a⟩, fun ⟨_, a⟩ => a⟩
  | ex _ ih =>
    obtain ⟨q, hq, he⟩ := ih
    refine ⟨_, hq.pair_rejection h, fun w => ?_⟩
    constructor
    · rintro ⟨a, t⟩
      obtain ⟨b, hb⟩ := (he (w, a)).mp t
      exact ⟨_, not_not.mpr ⟨a, b, rfl, hb⟩⟩
    · rintro ⟨_, t⟩
      obtain ⟨a, b, _, hb⟩ := not_not.mp t
      exact ⟨a, (he (w, a)).mpr ⟨b, hb⟩⟩

theorem StrictPredicate.rejection (h : IsSuccLimit β) {P : Obj β → Prop}
    (hp : StrictPredicate Mem P) :
    ∃ Q : Obj β → Obj β → Prop, Native2 Mem Q ∧ ∀ x, P x ↔ ∃ z, ¬ Q x z := by
  obtain ⟨q, n, he⟩ := SigmaTwo.packed h hp
  refine ⟨fun x z => q (![x], z), ?_, fun x => he ![x]⟩
  refine n.subst (f := fun w : Fin 2 → Obj β => (![w 0], w 1)) ?_
  intro _ ht
  cases ht with
  | last => exact .coord 1
  | prev ht =>
    obtain ⟨i, rfl⟩ := ht
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    exact .coord 0

theorem StrictGraph.rejection (h : IsSuccLimit β) {P : Obj β → Obj β → Prop}
    (hp : StrictGraph Mem P) :
    ∃ Q : Obj β → Obj β → Obj β → Prop, Native3 Mem Q ∧ ∀ x y, P x y ↔ ∃ z, ¬ Q x y z := by
  obtain ⟨q, n, he⟩ := SigmaTwo.packed h hp
  refine ⟨fun x y z => q (![x, y], z), ?_, fun x y => he ![x, y]⟩
  refine n.subst (f := fun w : Fin 3 → Obj β => (![w 0, w 1], w 2)) ?_
  intro _ ht
  cases ht with
  | last => exact .coord 2
  | prev ht =>
    obtain ⟨i, rfl⟩ := ht
    refine Fin.cases (Term.coord 0) (fun j => ?_) i
    exact Fin.cases (Term.coord 1) (fun k => Fin.elim0 k) j

end

end OrdinalRecursion
