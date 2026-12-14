module

public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Full

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L : ObjRel4 β} {O : ObjRel4 β} {P : ObjRel4 β} {C A : ObjRel5 β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

variable {D : Machine h l E T Rq U}

def Genuine (h : IsSuccLimit β) (l : CofBelow β) (E : Obj β → Obj β → Prop)
    (C A : ObjRel5 β) (z H : Obj β) : Prop :=
  H = Eval.quadruple (field 0 H) (field 1 H) (field 2 H) (Single.tail 3 H) ∧
  Single.Reached h l E A z (field 0 H) (field 1 H) ∧
  C z (field 0 H) (field 1 H) (field 2 H) (Single.tail 3 H)

theorem genuine_key : Genuine h l E C A z (Eval.quadruple n G Y u) ↔
    Single.Reached h l E A z n G ∧ C z n G Y u := by
  simp only [Genuine, Eval.quadruple, field, Single.tail, fst_pair, snd_pair, true_and]

theorem Program.genuine_bad (p : Program D Rs V P C A) :
    Native2 Mem (fun z H => ¬Genuine h l E C A z H) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have z := (@Term.coord (Obj β) 2 0).simple
  have H := (@Term.coord (Obj β) 2 1).simple
  have f := fun n => simple_field n H
  have s := Single.simple_tail 3 H
  have shape := H.eq (Eval.simple_pair (f 0) (Eval.simple_pair (f 1) (Eval.simple_pair (f 2) s)))
  have rej := (Single.reached_bad h l p.names p.validate).on_simple z (f 0) (f 1)
  have check := Single.native5_simple p.proposal.rejection z (f 0) (f 1) (f 2) s
  exact ((SigmaOne.matrix shape.neg).disj (rej.disj check)).congr
    (by intro w; simp only [Genuine, Eval.quadruple, not_and_or])

def Release (D : Machine h l E T Rq U) (Rs : ObjRel5 β) (V : ObjRel3 β)
    (C A : ObjRel5 β) (z x : Obj β) : Prop :=
  ∃ H j y t, x = Eval.triple (Eval.pair H j) y t ∧ Cut (sigmaOneCof β) t ∧
    ((t = zeroObj h ∧ ¬Genuine h l E C A z H) ∨ Cause D Rs V z H j y t)

theorem Program.release_native (p : Program D Rs V P C A) :
    Native2 Mem (Release D Rs V C A) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have args := @Term.coord (Obj β) 2
  have z := (args 0).lift.lift.lift.lift
  have x := (args 1).lift.lift.lift.lift
  have H := (Term.last (v := (coords (α := Obj β) 2))).lift.lift.lift
  have j := (Term.last (v := (Bind (coords (α := Obj β) 2)))).lift.lift
  have y := (Term.last (v := (Bind (Bind (coords (α := Obj β) 2))))).lift
  have t := (Term.last (v := (Bind (Bind (Bind (coords (α := Obj β) 2))))))
  have eq := x.simple.eq (Eval.simple_pair (Eval.simple_pair H.simple j.simple)
    (Eval.simple_pair y.simple t.simple))
  have sort := Bounded.cut h (sigmaOneCof_le h) t
  have no := (SigmaOne.matrix (Bounded.eq (R := Mem) t (.param (zeroObj h)))).conj
    (p.genuine_bad.apply z H)
  have hit := (cause_native D p.names p.scale p.programs).apply z H j y t
  exact ((SigmaOne.matrix eq).conj ((SigmaOne.matrix sort).conj (no.disj hit))).ex.ex.ex.ex

def Fixed (D : Machine h l E T Rq U) (Rs : ObjRel5 β) (V : ObjRel3 β)
    (C A : ObjRel5 β) (z : Obj β) : Prop :=
  ∀ x, U z x ↔ Release D Rs V C A z x

theorem Fixed.at_notice (f : Fixed D Rs V C A z) (ht : Cut (sigmaOneCof β) t) :
    U z (Eval.triple (Eval.pair H j) y t) ↔
      (t = zeroObj h ∧ ¬Genuine h l E C A z H) ∨ Cause D Rs V z H j y t := by
  rw [f]
  constructor
  · rintro ⟨_, _, _, _, eq, _, g⟩
    obtain ⟨eq₁, eq₂⟩ := Eval.pair_eq.mp eq
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp eq₁
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp eq₂
    exact g
  · exact fun g => ⟨_, _, _, _, rfl, ht, g⟩

theorem Fixed.never (f : Fixed D Rs V C A z) :
    (∀ t, Cut (sigmaOneCof β) t → ¬U z (Eval.triple (Eval.pair H j) y t)) ↔
      Genuine h l E C A z H ∧ ∀ t, Cut (sigmaOneCof β) t → ¬Cause D Rs V z H j y t := by
  constructor
  · intro no
    constructor
    · by_contra bad
      have h0 : Cut (sigmaOneCof β) (zeroObj h) := (cut_point h h.pos).mpr (sigmaOneCof_limit h).pos
      exact no _ h0 ((f.at_notice h0).mpr (.inl ⟨rfl, bad⟩))
    · exact fun t ht hit => no _ ht ((f.at_notice ht).mpr (.inr hit))
  · rintro ⟨g, no⟩ t ht a
    rcases (f.at_notice ht).mp a with ⟨_, b⟩ | hit
    · exact b g
    · exact no _ ht hit

end

end OrdinalRecursion.Batch
