module

public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Display
public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Static
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L : ObjRel4 β} {O : ObjRel4 β} {P : ObjRel4 β} {C A : ObjRel5 β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

variable {D : Machine h l E T Rq U} {g : Obj β}

def Ready (h : IsSuccLimit β) (l : CofBelow β) (E : Obj β → Obj β → Prop)
    (T : Ordinal.{u} → Ordinal.{u}) (Rq Rs : ObjRel5 β) (L : ObjRel4 β)
    (P : ObjRel4 β) (z n G Y : Obj β) :=
  ∃ B a b g, Y = Eval.quadruple B a b g ∧ Names h l n G ∧ P z n G B ∧ Prepared B ∧
    Bounds E T n G a ∧ Sufficient h l L Rq Rs z B a ∧ Raise a b ∧ Raise b g

theorem ready_strict (h : IsSuccLimit β) (l : CofBelow β)
    (e : Presentation E) (s : RegularScale β T)
    (pg : Programs h Rq Rs V) (live : Single.Live h (projectum β) L) (p : Single.Strict P) :
    SigmaTwo Mem (coords 4)
      (fun w => Ready h l E T Rq Rs L P (w 0) (w 1) (w 2) (w 3)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have args := @Term.coord (Obj β) 4
  have z := (args 0).lift.lift.lift.lift
  have n := (args 1).lift.lift.lift.lift
  have G := (args 2).lift.lift.lift.lift
  have Y := (args 3).lift.lift.lift.lift
  have B := (Term.last (v := (coords (α := Obj β) 4))).lift.lift.lift
  have a := (Term.last (v := (Bind (coords (α := Obj β) 4)))).lift.lift
  have b := (Term.last (v := (Bind (Bind (coords (α := Obj β) 4))))).lift
  have g := (Term.last (v := (Bind (Bind (Bind (coords (α := Obj β) 4))))))
  have inst : SigmaTwo Mem (Bind (Bind (Bind (Bind (coords 4)))))
      (fun w => P (w.1.1.1.1 0) (w.1.1.1.1 1) (w.1.1.1.1 2) w.1.1.1.2) := by
    refine p.strict.subst (f := fun w : ((((Fin 4 → Obj β) × Obj β) × Obj β) × Obj β) × Obj β =>
      ![w.1.1.1.1 0, w.1.1.1.1 1, w.1.1.1.1 2, w.1.1.1.2]) ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact z
    · exact n
    · exact G
    · exact B
  have eq := Y.simple.eq (Eval.simple_pair B.simple (Eval.simple_pair a.simple
    (Eval.simple_pair b.simple g.simple)))
  have names := names_bounded h l n G
  have prep := bounded_prepared h l B.simple
  have bd := (SigmaTwo.rejection ((bounds_bad h l e s).apply n G a)).congr (fun _ => not_not)
  have tests := sufficient_strict h l pg live z B a
  have sizes := ((l.cardinalBound_internal h).bounded a b).conj
    ((l.cardinalBound_internal h).bounded b g)
  exact ((SigmaOne.matrix eq).strict.conj ((SigmaOne.matrix names).strict.conj (inst.conj
    ((SigmaOne.matrix prep).strict.conj (bd.conj
      (tests.conj (SigmaOne.matrix sizes).strict)))))).ex.ex.ex.ex

theorem ready_exists (h : IsSuccLimit β) (l : CofBelow β)
    (e : Presentation E) (s : RegularScale β T)
    (pg : Programs h Rq Rs V) (live : Single.Live h (projectum β) L)
    (v : Names h l n G) (p : P z n G B) (ok : Prepared B) :
    ∃ Y, Ready h l E T Rq Rs L P z n G Y := by
  obtain ⟨a, bd, t⟩ := common_bound h l e s pg live z ok v
  obtain ⟨b, m⟩ := raise_exists h l bd.1
  obtain ⟨g, q⟩ := raise_exists h l (m.cut h l)
  exact ⟨_, B, a, b, g, rfl, v, p, ok, bd, t, m, q⟩

structure Setup (D : Machine h l E T Rq U) (Rs : ObjRel5 β) (V : ObjRel3 β)
    (P : ObjRel4 β) (C : ObjRel5 β) : Prop where
  names : Presentation E
  scale : RegularScale β T
  programs : Programs h Rq Rs V
  proposal : Single.Certificate (Ready h l E T Rq Rs D.Lives P) C

theorem setup_exists (D : Machine h l E T Rq U) (e : Presentation E) (s : RegularScale β T)
    (pg : Programs h Rq Rs V) (p : Single.Strict P) : ∃ C, Setup D Rs V P C := by
  obtain ⟨C, c⟩ := Single.certificate h l e (ready_strict h l e s pg D.live_map p)
  exact ⟨C, e, s, pg, c⟩

namespace Setup

variable (p : Setup D Rs V P C)
include p

theorem valid (u : C z n G (Eval.quadruple B a b g) w) :
    Names h l n G ∧ P z n G B ∧ Prepared B ∧ Bounds E T n G a ∧
    Sufficient h l D.Lives Rq Rs z B a ∧ Raise a b ∧ Raise b g := by
  obtain ⟨_, _, _, _, eq, v⟩ := p.proposal.sound _ _ _ _ _ u
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Eval.quadruple_eq.mp eq
  exact v

theorem size (u : C z n G (Eval.quadruple B a b g) w) :
    ∃ r χ, Sized h E T (Eval.quadruple n G (Eval.quadruple B a b g) w) r χ := by
  obtain ⟨_, _, ok, _, _, _, m⟩ := p.valid u
  apply sized_exists h p.names p.scale
  · rwa [prep_key]
  · rw [protect_key]
    exact m.cut h l

theorem above {j I : Obj β} (u : C z n G (Eval.quadruple B a b g) w)
    (sz : Sized h E T (Eval.quadruple n G (Eval.quadruple B a b g) w) r χ)
    (pr : Single.Prior E G j X) (eq : rawIndex X = I)
    (hi : Cut (projectumCof β) I)
    (static : theta β ≤ projectumCof β → I = zeroObj h) : Mem I r ∨ I = r := by
  obtain ⟨_, _, _, bd, _, b₁, b₂⟩ := p.valid u
  obtain ⟨hr, f, t, _, gm, _, _, q⟩ := sz.facts p.scale
  by_cases le : theta β ≤ projectumCof β
  · exact .inr ((static le).trans (f le).symm)
  have atχ := t (lt_of_not_ge le)
  obtain ⟨o, ho, eo, χo⟩ := atχ
  obtain ⟨k, hk, ek⟩ := mem_toZFSet_iff.mp hi
  let y := point h ((p.scale.native.maps k hk).trans_le (projectum_le h))
  have gk : Graph (projectumCof β) T (rawIndex X) y :=
    ⟨k, hk, ek.trans (congrArg Subtype.val eq.symm), rfl⟩
  have ma := (bd.2.2 _ _ pr).2 _ gk
  rw [protect_key] at gm
  have ord := (isOrdinal_toZFSet (T o)).isTransitive
  have sub : χ.val.IsTransitive := by rw [← χo]; exact ord
  have less : T k < T o := toZFSet_mem_toZFSet_iff.mp (by
    rw [χo]
    exact sub.mem_trans ma (sub.mem_trans (b₁.mem h l) (sub.mem_trans (b₂.mem h l) gm)))
  have lt := lt_of_not_ge fun ge => less.not_ge (p.scale.mono ho hk ge)
  exact .inl (by unfold Mem; rw [← ek, ← eo]; exact toZFSet_mem_toZFSet_iff.mpr lt)

end Setup

end

end OrdinalRecursion.Batch
