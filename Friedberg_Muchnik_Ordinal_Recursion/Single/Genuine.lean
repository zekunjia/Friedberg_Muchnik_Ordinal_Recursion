module

public import Friedberg_Muchnik_Ordinal_Recursion.Single.Install
public import Friedberg_Muchnik_Ordinal_Recursion.Single.Short

namespace OrdinalRecursion.Single

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β κ : Ordinal.{u}} {E : Obj β → Obj β → Prop} {U : Obj β → Obj β → Prop}
  {h : IsSuccLimit β} {l : CofBelow β} {hk : κ < projectum β}
  {L : ObjRel4 β} {P : ObjRel4 β} {C : ObjRel5 β}
  {z n G X Y W V j i a b t s B ν H F w u : Obj β}

open Issue
variable {A : ObjRel5 β} {Q m data : Obj β}

noncomputable def tail : ℕ → Obj β → Obj β
  | 0, x => x
  | n + 1, x => tail n (snd x)

theorem simple_tail {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x : Γ → Obj β}
    (n : ℕ) (hx : Simple v x) : Simple v (fun w => tail n (x w)) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih (simple_snd hx)

noncomputable def job (i W m n G w data ν B a : Obj β) : Obj β :=
  Eval.quadruple i W m (Eval.quintuple n G w (Eval.quintuple data i W ν B) a)

noncomputable def listField (Q : Obj β) := tail 4 (field 6 Q)

theorem list_job : listField (job i W m n G w data ν B a) = B := by
  simp only [listField, job, Eval.quadruple, Eval.quintuple, Eval.quintuple,
    tail, field, fst_pair, snd_pair]

noncomputable def assemble (Q : Obj β) : Obj β :=
  job (field 0 Q) (field 1 Q) (field 2 Q) (field 3 Q) (field 4 Q) (field 5 Q)
    (fst (field 6 Q)) (field 3 (field 6 Q)) (listField Q) (tail 7 Q)

theorem assemble_job :
    assemble (job i W m n G w data ν B a) = job i W m n G w data ν B a := by
  simp only [assemble, listField, job, Eval.quadruple, Eval.quintuple, Eval.quintuple,
    tail, field, fst_pair, snd_pair]

def Genuine (h : IsSuccLimit β) (l : CofBelow β) (E : Obj β → Obj β → Prop)
    (C A : ObjRel5 β) (z Q : Obj β) : Prop :=
  Q = assemble Q ∧ Boost (field 3 (field 6 Q)) (tail 7 Q) (field 2 Q) ∧
  Reached h l E A z (field 3 Q) (field 4 Q) ∧
  C z (field 3 Q) (field 4 Q) (Eval.pair (field 6 Q) (tail 7 Q)) (field 5 Q)

theorem genuine_job : Genuine h l E C A z (job i W m n G w data ν B a) ↔
    Boost ν a m ∧ Reached h l E A z n G ∧
      C z n G (Eval.pair (Eval.quintuple data i W ν B) a) w := by
  rw [Genuine, assemble_job, and_iff_right rfl]
  simp only [job, Eval.quadruple, Eval.quintuple, Eval.quintuple, tail, field, fst_pair, snd_pair]

theorem unpack_job (g : Genuine h l E C A z Q) :
    ∃ i W m n G w data ν B a, Q = job i W m n G w data ν B a ∧ Boost ν a m ∧
      Reached h l E A z n G ∧ C z n G (Eval.pair (Eval.quintuple data i W ν B) a) w := by
  have eq := g.1
  conv at g => rhs; rw [eq]
  exact ⟨_, _, _, _, _, _, _, _, _, _, eq, genuine_job.mp g⟩

theorem simple_assemble {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x : Γ → Obj β}
    (hx : Simple v x) : Simple v (fun w => assemble (x w)) := by
  have f := fun n => simple_field n hx
  have c := Eval.simple_quintuple (simple_fst (f 6)) (f 0) (f 1) (simple_field 3 (f 6))
    (simple_tail 4 (f 6))
  exact Eval.simple_quadruple (f 0) (f 1) (f 2) (Eval.simple_pair (f 3) (Eval.simple_pair (f 4)
    (Eval.simple_pair (f 5) (Eval.simple_pair c (simple_tail 7 hx)))))

theorem genuine_bad (h : IsSuccLimit β) (l : CofBelow β) (e : Presentation E)
    {R : ObjRel4 β} (c : Certificate P C) (p : Certificate R A) :
    Native2 Mem (fun z Q => ¬Genuine h l E C A z Q) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have z := (@Term.coord (Obj β) 2 0).simple
  have q := (@Term.coord (Obj β) 2 1).simple
  have f := fun n => simple_field n q
  have shape := q.eq (simple_assemble q)
  have hc := High.simple_matrix (p := Boost) (bounded_boost h l (.coord 0) (.coord 1) (.coord 2))
    (simple_field 3 (f 6)) (simple_tail 7 q) (f 2)
  have rej := (reached_bad h l e p).on_simple z (f 3) (f 4)
  have check := native5_simple c.rejection z (f 3) (f 4)
    (Eval.simple_pair (f 6) (simple_tail 7 q)) (f 5)
  exact ((SigmaOne.matrix shape.neg).disj ((SigmaOne.matrix hc.neg).disj
    (rej.disj check))).congr (by intro w; simp only [Genuine, not_and_or])

def Cause (E : Obj β → Obj β → Prop) (B y t : Obj β) : Prop :=
  ∃ j b U, TripleAt B j b t ∧ E b U ∧ Mem y U

theorem cause_native (e : Presentation E) : Native3 Mem (Cause E) := by
  have v := @Term.coord (Obj β) 3
  have j := (Term.last (v := coords (α := Obj β) 3)).lift.lift
  have b := (Term.last (v := Bind (coords (α := Obj β) 3))).lift
  have m := bounded_tripleAt (v 0).lift.lift.lift j b (v 2).lift.lift.lift
  exact ((SigmaOne.matrix m).conj ((e.native.apply b .last).conj
    (.matrix (.mem (v 1).lift.lift.lift .last)))).ex.ex.ex

def Release (h : IsSuccLimit β) (l : CofBelow β) (E : Obj β → Obj β → Prop)
    (C A : ObjRel5 β) (z x : Obj β) : Prop :=
  ∃ Q y t, x = Eval.triple Q y t ∧ Cut (sigmaOneCof β) t ∧
    ((t = zeroObj h ∧ ¬Genuine h l E C A z Q) ∨ Cause E (listField Q) y t)

theorem release_native (h : IsSuccLimit β) (l : CofBelow β) (e : Presentation E)
    {R : ObjRel4 β} (c : Certificate P C) (p : Certificate R A) :
    Native2 Mem (Release h l E C A) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have v := @Term.coord (Obj β) 2
  have Q := (Term.last (v := coords (α := Obj β) 2)).lift.lift
  have y := (Term.last (v := Bind (coords (α := Obj β) 2))).lift
  have t := Term.last (v := Bind (Bind (coords (α := Obj β) 2)))
  have eq := (v 1).lift.lift.lift.simple.eq
    (Eval.simple_pair Q.simple (Eval.simple_pair y.simple t.simple))
  have sort := Bounded.cut h (sigmaOneCof_le h) t
  have no := (SigmaOne.matrix (Bounded.eq (R := Mem) t (.param (zeroObj h)))).conj
    ((genuine_bad h l e c p).apply (v 0).lift.lift.lift Q)
  have hit := (cause_native e).on_simple (simple_tail 4 (simple_field 6 Q.simple)) y.simple t.simple
  exact ((SigmaOne.matrix eq).conj ((SigmaOne.matrix sort).conj (no.disj hit))).ex.ex.ex

def Fixed (h : IsSuccLimit β) (l : CofBelow β) (E U : Obj β → Obj β → Prop)
    (C A : ObjRel5 β) (z : Obj β) : Prop :=
  ∀ x, U z x ↔ Release h l E C A z x

theorem Fixed.at_notice (f : Fixed h l E U C A z) {y : Obj β} (ht : Cut (sigmaOneCof β) t) :
    U z (Eval.triple Q y t) ↔
      (t = zeroObj h ∧ ¬Genuine h l E C A z Q) ∨ Cause E (listField Q) y t := by
  rw [f]
  constructor
  · rintro ⟨_, _, _, eq, _, g⟩
    obtain ⟨rfl, eq'⟩ := Eval.pair_eq.mp eq
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp eq'
    exact g
  · exact fun g => ⟨_, _, _, rfl, ht, g⟩

theorem Fixed.never (f : Fixed h l E U C A z) {y : Obj β}
    (ok : ListOK ν B) (eq : listField Q = B) :
    (∀ t, Cut (sigmaOneCof β) t → ¬U z (Eval.triple Q y t)) ↔
      Genuine h l E C A z Q ∧ ¬Stops E B y := by
  constructor
  · intro no
    constructor
    · by_contra bad
      have h0 : Cut (sigmaOneCof β) (zeroObj h) := (cut_point h h.pos).mpr (sigmaOneCof_limit h).pos
      exact no _ h0 ((f.at_notice h0).mpr (.inl ⟨rfl, bad⟩))
    · rintro ⟨j, b, t, V, m, e, u⟩
      have ht := (m.cuts ok).2.2
      exact no _ ht ((f.at_notice ht).mpr (.inr ⟨j, b, V, eq.symm ▸ m, e, u⟩))
  · rintro ⟨g, no⟩ t ht a
    rcases (f.at_notice ht).mp a with ⟨_, b⟩ | ⟨j, b, V, m, e, u⟩
    · exact b g
    · exact no ⟨j, b, t, V, eq ▸ m, e, u⟩

end

end OrdinalRecursion.Single
