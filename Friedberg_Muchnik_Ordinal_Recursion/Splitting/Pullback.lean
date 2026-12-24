module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Collection

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u

variable {β : Ordinal.{u}} {f : Obj β → Obj β}

def DirectImage (f : Obj β → Obj β) (D B : Obj β) : Prop :=
  ∀ y, Mem y B ↔ ∃ x, Mem x D ∧ f x = y

theorem directImage_native (h : IsSuccLimit β) (hc : Collection β)
    (nf : Native2 Mem (fun x y => f x = y)) : Native2 Mem (DirectImage f) := by
  have d := @Term.coord (Obj β) 2 0
  have b := @Term.coord (Obj β) 2 1
  have a := Term.last (v := coords (α := Obj β) 2)
  have m := bounded_forall h hc b
    ((SigmaOne.matrix (.mem .last d.lift.lift)).conj (nf.apply .last a.lift)).ex
  have n := bounded_forall h hc d
    ((SigmaOne.matrix (.mem .last b.lift.lift)).conj (nf.apply a.lift .last)).ex
  refine (m.conj n).congr ?_
  intro w
  constructor
  · rintro ⟨l, r⟩ y
    refine ⟨l y, ?_⟩
    rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, eq⟩ := r x hx
    rw [show f x = y from eq]
    exact hy
  · intro e
    exact ⟨fun y => (e y).1, fun x hx => ⟨f x, (e _).2 ⟨x, hx, rfl⟩, rfl⟩⟩

theorem directImage_exists (h : IsSuccLimit β) (hc : Collection β)
    (nf : Native2 Mem (fun x y => f x = y)) (D : Obj β) : ∃ B, DirectImage f D B := by
  obtain ⟨p, b, spec⟩ := nf.matrix3 h
  have c : LocalCollection.Collects D := fun E n => hc E n D
  obtain ⟨A, rows⟩ := c.rows b (fun x _ => ⟨f x, (spec x _).1 rfl⟩)
  let R := fun y => ∃ x, Mem x D ∧ ∃ w, Mem w A ∧ p x y w
  have m : Bounded Mem (coords 1) (fun v => R (v 0)) := by
    have y := @Term.coord (Obj β) 1 0
    have x := Term.last (v := coords (α := Obj β) 1)
    exact (Term.param D).simple.bex ((Term.param A).simple.bex
      (b.apply x.lift y.lift.lift .last))
  obtain ⟨B, g⟩ := Bounded.separate (p := R) m A
  refine ⟨B, fun y => ?_⟩
  rw [g]
  constructor
  · rintro ⟨_, x, hx, w, _, ok⟩
    exact ⟨x, hx, (spec x y).2 ⟨w, ok⟩⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, w, hw, ok⟩ := rows x hx
    rw [(spec x y).2 ⟨w, ok⟩]
    exact ⟨hy, x, hx, w, hw, ok⟩

theorem strong_of_preimage (h : IsSuccLimit β) (hc : Collection β)
    (nf : Native2 Mem (fun x y => f x = y)) {A B : Obj β → Prop}
    (e : ∀ x, A x ↔ B (f x)) : Strong Mem A B := by
  have n := directImage_native h hc nf
  refine ⟨fun P N U V => DirectImage f P U ∧ DirectImage f N V,
    (n.apply (.coord 0) (.coord 2)).conj (n.apply (.coord 1) (.coord 3)), ?_⟩
  intro P N
  constructor
  · rintro ⟨p, a⟩
    obtain ⟨U, u⟩ := directImage_exists h hc nf P
    obtain ⟨V, v⟩ := directImage_exists h hc nf N
    refine ⟨U, V, ⟨u, v⟩, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (u y).1 hy
      exact (e x).1 (p x hx)
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (v y).1 hy
      exact fun b => a x hx ((e x).2 b)
  · rintro ⟨U, V, ⟨u, v⟩, p, a⟩
    exact ⟨fun x hx => (e x).2 (p _ ((u _).2 ⟨x, hx, rfl⟩)),
      fun x hx b => a _ ((v _).2 ⟨x, hx, rfl⟩) ((e x).1 b)⟩

end OrdinalRecursion.Splitting
