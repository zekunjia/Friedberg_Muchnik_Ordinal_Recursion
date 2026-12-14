module

public import Friedberg_Muchnik_Ordinal_Recursion.Certificates
public import Friedberg_Muchnik_Ordinal_Recursion.Witness

namespace OrdinalRecursion.FixedPoint

@[expose] public section

universe u

open Eval

abbrev Table (β : Ordinal.{u}) :=
  Obj β → Obj β → Obj β → Obj β → Obj β → Prop

variable {β : Ordinal.{u}} (h : Order.IsSuccLimit β) {T : Table β}

def sectionOf (T : Table β) (z x : Obj β) : Prop :=
  ∃ e t, z = pair e t ∧ T e t x (ops h).empty (ops h).empty

theorem section_pair (e t x : Obj β) :
    sectionOf h T (pair e t) x ↔ T e t x (ops h).empty (ops h).empty := by
  constructor
  · rintro ⟨a, b, he, ht⟩
    obtain ⟨rfl, rfl⟩ := pair_eq.mp he
    exact ht
  · exact fun ht => ⟨e, t, rfl, ht⟩

theorem native (u : Universal Mem T) : Native2 Mem (sectionOf h T) := by
  have z := @Term.coord (Obj β) 2 0
  have x := @Term.coord (Obj β) 2 1
  have e := Term.last (v := coords (α := Obj β) 2)
  have q := z.lift.lift.simple.eq (simple_pair e.lift.simple Term.last.simple)
  have t := u.1.apply e.lift .last x.lift.lift (.param (ops h).empty) (.param (ops h).empty)
  exact ((SigmaOne.matrix q).conj t).ex.ex

theorem single_witness (u : Universal Mem T) :
    ∃ p : (Fin 3 → Obj β) → Prop, Bounded Mem (coords 3) p ∧
    ∀ z x, sectionOf h T z x ↔ ∃ w, p ![z, x, w] := by
  obtain ⟨p, hp, he⟩ := SigmaOne.packed h (native h u)
  let f := fun w : Fin 3 → Obj β => (![w 0, w 1], w 2)
  refine ⟨fun w => p (f w), hp.subst (f := f) ?_, ?_⟩
  · intro t ht
    cases ht with
    | last => exact .coord 2
    | prev hu =>
      obtain ⟨i, rfl⟩ := hu
      refine Fin.cases ?_ (fun j => ?_) i
      · exact .coord 0
      · refine Fin.cases ?_ (fun k => Fin.elim0 k) j
        exact .coord 1
  · exact fun z x => he ![z, x]

theorem insertion (u : Universal Mem T) {Φ : Obj β → Obj β → Prop}
    (hn : Native2 Mem Φ) :
    ∃ e, ∀ t x, sectionOf h T (pair e t) x ↔ Φ t x := by
  have hn' : Native4 Mem (fun t x _ _ => Φ t x) := hn.apply (.coord 0) (.coord 1)
  obtain ⟨e, he⟩ := u.2 _ hn'
  refine ⟨e, fun t x => (section_pair h _ _ _).trans ?_⟩
  exact (he t x _ _).symm

theorem universal (u : Universal Mem T) (X : Obj β → Prop) :
    Native1 Mem X ↔ ∃ z, ∀ x, sectionOf h T z x ↔ X x := by
  constructor
  · intro hn
    have lifted : Native2 Mem (fun _ x => X x) := hn.apply (.coord 1)
    obtain ⟨e, he⟩ := insertion h u lifted
    exact ⟨pair e (ops h).empty, he _⟩
  · rintro ⟨z, hz⟩
    exact ((native h u).apply (.param z) (.coord 0)).congr (fun w => hz (w 0))

theorem fixed (u : Universal Mem T) {Ψ : Obj β → Obj β → Prop}
    (hn : Native2 Mem Ψ) : ∃ z, ∀ x, sectionOf h T z x ↔ Ψ z x := by
  have diag : Native2 Mem (fun t x => Ψ (pair t t) x) := by
    have t := @Term.coord (Obj β) 2 0
    have x := @Term.coord (Obj β) 2 1
    exact (SigmaOne.matrix (Term.last.simple.eq (simple_pair t.lift.simple t.lift.simple))).conj
      (hn.apply .last x.lift) |>.ex |>.congr (by intro w; simp)
  obtain ⟨e, he⟩ := insertion h u diag
  exact ⟨pair e e, he e⟩

theorem insertion_parameter (u : Universal Mem T) {Φ : Obj β → Obj β → Obj β → Prop}
    (hn : Native3 Mem Φ) :
    ∃ e, ∀ t x a, sectionOf h T (pair e (pair t a)) x ↔ Φ t x a := by
  let F := fun s x : Obj β => ∃ t a, s = pair t a ∧ Φ t x a
  have hF : Native2 Mem F := by
    have s := @Term.coord (Obj β) 2 0
    have x := @Term.coord (Obj β) 2 1
    have t := Term.last (v := coords (α := Obj β) 2)
    have q := s.lift.lift.simple.eq (simple_pair t.lift.simple Term.last.simple)
    exact ((SigmaOne.matrix q).conj (hn.apply t.lift x.lift.lift .last)).ex.ex
  obtain ⟨e, he⟩ := insertion h u hF
  refine ⟨e, ?_⟩
  intro t x a
  rw [he]
  constructor
  · rintro ⟨s, b, heq, hp⟩
    obtain ⟨rfl, rfl⟩ := pair_eq.mp heq
    exact hp
  · exact fun hp => ⟨t, a, rfl, hp⟩

def descriptor : RudExpr 2 :=
  .orderedPair (.var 0) (.orderedPair (.var 0) (.var 1))

theorem eval_descriptor (e a : Obj β) :
    descriptor.evalObj ![e, a] = pair e (pair e a) := by
  apply Subtype.ext
  simp only [descriptor, RudExpr.evalObj, RudExpr.eval_orderedPair, RudExpr.eval]
  rfl

theorem fixed_parameter (u : Universal Mem T) {Ψ : Obj β → Obj β → Obj β → Prop}
    (hn : Native3 Mem Ψ) :
    ∃ e, ∀ x a, sectionOf h T (pair e (pair e a)) x ↔ Ψ (pair e (pair e a)) x a := by
  have diag : Native3 Mem (fun t x a => Ψ (pair t (pair t a)) x a) := by
    have t := @Term.coord (Obj β) 3 0
    have x := @Term.coord (Obj β) 3 1
    have a := @Term.coord (Obj β) 3 2
    have term := simple_pair t.lift.simple (simple_pair t.lift.simple a.lift.simple)
    exact ((SigmaOne.matrix (Term.last.simple.eq term)).conj
      (hn.apply .last x.lift a.lift)).ex.congr (by intro w; simp)
  obtain ⟨e, he⟩ := insertion_parameter h u diag
  exact ⟨e, he e⟩

def table (T : Table β) (z a b c d : Obj β) : Prop :=
  sectionOf h T z (pair a (pair b (pair c d)))

theorem table_spec (u : Universal Mem T) : Universal Mem (table h T) := by
  constructor
  · have t := @Term.coord (Obj β) 5
    have last := simple_pair (t 3).lift.simple (t 4).lift.simple
    have tail := simple_pair (t 2).lift.simple last
    have q := Term.last.simple.eq (simple_pair (t 1).lift.simple tail)
    exact ((SigmaOne.matrix q).conj ((native h u).apply (t 0).lift .last)).ex.congr
      (by intro w; simp [table])
  · intro E hn
    let X := fun x : Obj β => ∃ a b c d, x = pair a (pair b (pair c d)) ∧ E a b c d
    have hx : Native1 Mem X := by
      have x := @Term.coord (Obj β) 1 0
      have a := Term.last (v := coords (α := Obj β) 1)
      have b := Term.last (v := Bind (coords (α := Obj β) 1))
      have c := Term.last (v := Bind (Bind (coords (α := Obj β) 1)))
      have last := simple_pair c.lift.simple Term.last.simple
      have tail := simple_pair b.lift.lift.simple last
      have eq := x.lift.lift.lift.lift.simple.eq (simple_pair a.lift.lift.lift.simple tail)
      exact ((SigmaOne.matrix eq).conj
        (hn.apply a.lift.lift.lift b.lift.lift c.lift .last)).ex.ex.ex.ex
    obtain ⟨z, hz⟩ := (universal h u X).mp hx
    refine ⟨z, ?_⟩
    intro a b c d
    unfold table
    rw [hz]
    constructor
    · exact fun he => ⟨a, b, c, d, rfl, he⟩
    · rintro ⟨i, j, k, l, he, he'⟩
      obtain ⟨rfl, h₁⟩ := pair_eq.mp he
      obtain ⟨rfl, h₂⟩ := pair_eq.mp h₁
      obtain ⟨rfl, rfl⟩ := pair_eq.mp h₂
      exact he'

end

end OrdinalRecursion.FixedPoint
