module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Tables

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

def Via (F : Question β) (T : Four β) : Prop :=
  ∃ R, Native6 R ∧ ∀ P N, F P N ↔ ∃ U V S D, R P N U V S D ∧ T U V S D

def ToOracle (T : Four β) (A : Obj β → Prop) : Prop :=
  ∃ R, Native6 R ∧ ∀ P N S D, T P N S D ↔ ∃ U V, R P N S D U V ∧ H Mem A U V

variable {A B : Obj β → Prop} {T : Four β}

theorem Via.toOracle (a : Via (H Mem A) T) (b : ToOracle T B) : Strong Mem A B := by
  obtain ⟨R, nr, r⟩ := a
  obtain ⟨Q, nq, q⟩ := b
  refine ⟨fun P N U V => ∃ x y s t, R P N x y s t ∧ Q x y s t U V, ?_, ?_⟩
  · let v := coords (α := Obj β) 4
    have c := @Term.coord (Obj β) 4
    have x := (Term.last (v := v)).lift.lift.lift
    have y := (Term.last (v := Bind v)).lift.lift
    have s := (Term.last (v := Bind (Bind v))).lift
    have t := Term.last (v := Bind (Bind (Bind v)))
    exact ((nr.apply (c 0).lift.lift.lift.lift (c 1).lift.lift.lift.lift x y s t).conj
      (nq.apply x y s t (c 2).lift.lift.lift.lift (c 3).lift.lift.lift.lift)).ex.ex.ex.ex
  · intro P N
    rw [r]
    constructor
    · rintro ⟨x, y, s, t, hr, ht⟩
      obtain ⟨U, V, hq, hv⟩ := (q x y s t).mp ht
      exact ⟨U, V, ⟨x, y, s, t, hr, hq⟩, hv⟩
    · rintro ⟨U, V, ⟨x, y, s, t, hr, hq⟩, hv⟩
      exact ⟨x, y, s, t, hr, (q x y s t).mpr ⟨U, V, hq, hv⟩⟩

theorem ToOracle.trans (a : ToOracle T A) (b : Strong Mem A B) : ToOracle T B := by
  obtain ⟨R, nr, r⟩ := a
  obtain ⟨Q, nq, q⟩ := b
  refine ⟨fun P N S D U V => ∃ x y, R P N S D x y ∧ Q x y U V, ?_, ?_⟩
  · have c := @Term.coord (Obj β) 6
    have x := (Term.last (v := coords (α := Obj β) 6)).lift
    exact ((nr.apply (c 0).lift.lift (c 1).lift.lift (c 2).lift.lift (c 3).lift.lift x .last).conj
      (nq.apply x .last (c 4).lift.lift (c 5).lift.lift)).ex.ex
  · intro P N S D
    rw [r]
    constructor
    · rintro ⟨x, y, hr, ht⟩
      obtain ⟨U, V, hq, hv⟩ := (q x y).mp ht
      exact ⟨U, V, ⟨x, y, hr, hq⟩, hv⟩
    · rintro ⟨U, V, ⟨x, y, hr, hq⟩, hv⟩
      exact ⟨x, y, hr, (q x y).mpr ⟨U, V, hq, hv⟩⟩

end OrdinalRecursion.Splitting
