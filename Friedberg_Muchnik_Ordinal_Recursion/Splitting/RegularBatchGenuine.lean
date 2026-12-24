module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularBatchRun

@[expose] public section

namespace OrdinalRecursion.Splitting.RegularBatch

open Ordinal Order High Eval Batch

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  {E U : Obj β → Obj β → Prop} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L P F : ObjRel4 β} {z n G B a b x t W j i k Q X Y R w S K r : Obj β}
  {T : Ordinal.{u} → Ordinal.{u}}

noncomputable def ticket (W a K j : Obj β) := triple W a (pair K j)

def Genuine (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (E : Obj β → Obj β → Prop) (Rq : ObjRel5 β) (F : ObjRel4 β) (z x : Obj β) :=
  let K := field 3 x
  let j := Single.tail 4 x
  let n := fst K
  let G := field 1 K
  let w := tripleTail K
  x = pair (fst x) (ticket (field 1 x) (bound w) (triple n G w) j) ∧
    Reached h l E F z n G ∧ F z n G w ∧ Mem j (fst (cmd w)) ∧ Approximates.Hit (slots w) j ∧
    ∀ i W, Rq (cmd w) j (zeroObj h) i W → fst x = i ∧ field 1 x = W

theorem genuine_iff :
    Genuine h l E Rq F z (pair i (ticket W (bound w) (triple n G w) j)) ↔
      Reached h l E F z n G ∧ F z n G w ∧ Mem j (fst (cmd w)) ∧ Approximates.Hit (slots w) j ∧
        ∀ i' W', Rq (cmd w) j (zeroObj h) i' W' → i = i' ∧ W = W' := by
  simp only [Genuine, ticket, triple, Single.tail, tripleTail, field, fst_pair, snd_pair, true_and]

namespace Plan

variable (c : Plan h Rq Rs L P F)
include c

theorem genuine_reject (l : sigmaOneCof β < projectum β)
    (e : Presentation E) (p : Programs h Rq Rs V) :
    Native2 Mem (fun z x => ¬ Genuine h l E Rq F z x) := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := @Term.coord (Obj β) 2
  have x := (t 1).simple
  have i := simple_fst x
  have W := simple_field 1 x
  have K := simple_field 3 x
  have j := Single.simple_tail 4 x
  have n := simple_fst K
  have G := simple_field 1 K
  have w := simple_snd (simple_snd K)
  have g := simple_fst w
  have B := simple_fst g
  have a := simple_field 1 g
  have S := simple_snd (simple_snd g)
  have k := x.eq (simple_pair i (simple_triple W a (simple_pair (simple_triple n G w) j)))
  have f := (c.reached_bad e l).on_simple (t 0).simple n G
  have m := c.reject.on_simple (t 0).simple n G w
  have d := j.mem (simple_fst B)
  have u := (Term.param (point h (l.trans_le (projectum_le h)))).simple.bex
    ((simple_pair j.lift Term.last.simple).mem S.lift)
  have r := (Term.last (v := coords (α := Obj β) 2)).lift.simple
  have rq := Single.native5_simple p.request B.lift.lift j.lift.lift
    (Term.param (zeroObj h)).simple r Term.last.simple
  have bad := ((i.lift.lift.eq r).conj (W.lift.lift.eq Term.last.simple)).neg
  refine ((SigmaOne.matrix k.neg).disj (f.disj (m.disj ((SigmaOne.matrix d.neg).disj
    ((SigmaOne.matrix u.neg).disj (rq.conj (.matrix bad)).ex.ex))))).congr ?_
  intro v
  simp only [Genuine, ticket, bound, cmd, slots, tripleTail, Approximates.Hit,
    not_and_or, not_forall, exists_prop, Cut, Mem, point]

theorem genuine (p : Programs h Rq Rs V) (u : Reached h l E F z n G)
    (f : F z n G w) (a : Mem j (fst (cmd w))) (r : Rq (cmd w) j (zeroObj h) i W) :
    Genuine h l E Rq F z (pair i (ticket W (bound w) (triple n G w) j)) := by
  obtain ⟨_, b, _, t⟩ := c.valid _ _ _ _ f
  exact genuine_iff.mpr ⟨u, f, a, (t j a).mpr ⟨i, W, r⟩, fun i' W' =>
    p.request_unique _ _ _ _ _ _ _ b a (zero_index h) r⟩

theorem real (a : Genuine h l E Rq F z (pair i Q)) :
    ∃ n G w j W, Q = ticket W (bound w) (triple n G w) j ∧
      Reached h l E F z n G ∧ F z n G w ∧ Mem j (fst (cmd w)) ∧ Rq (cmd w) j (zeroObj h) i W := by
  have eq := a.1
  have q := (pair_eq.mp eq).2
  rw [q] at a
  obtain ⟨u,f,m,t,b⟩ := genuine_iff.mp a
  obtain ⟨_, _, _, k⟩ := c.valid _ _ _ _ f
  obtain ⟨i', W', g⟩ := (k _ m).mp t
  obtain ⟨v, r⟩ := b _ _ g
  refine ⟨_, _, _, _, _, q, u, f, m, ?_⟩
  rw [← v, ← r] at g
  exact g

end Plan

end OrdinalRecursion.Splitting.RegularBatch
