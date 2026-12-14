module

public import Friedberg_Muchnik_Ordinal_Recursion.PairSelect
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Single

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β κ : Ordinal.{u}} {E : Obj β → Obj β → Prop} {U : Obj β → Obj β → Prop}
  {h : IsSuccLimit β} {l : CofBelow β} {hk : κ < projectum β}
  {L : LiveMap β} {P : Instruction β} {C : Checked β}
  {z n G X Y W V j i a b t s B ν H F w u : Obj β}

noncomputable def payload (n G w X a : Obj β) :=
  Eval.pair n (Eval.pair G (Eval.pair w (Eval.pair X a)))

theorem payload_inj {n' G' w' X' a' : Obj β} :
    payload n G w X a = payload n' G' w' X' a' ↔
      n = n' ∧ G = G' ∧ w = w' ∧ X = X' ∧ a = a' := by
  simp only [payload, Eval.pair_eq]

variable (D : Machine h l hk E U) {R : Step β}

def Reply (R : Step β) (z Q X a s Y : Obj β) : Prop :=
  (∃ data, X = blank h data ∧ s = zeroObj h ∧ Y = zeroObj h) ∨
  ∃ data i W ν B m F, X = request data i W ν B ∧ Issue.Boost ν a m ∧
    Fetch D z i (Issue.ticket i W m Q) s F ∧ R B F Y

theorem reply_strict (f : Filter h l E R) {Γ : Type (u+1)} {v : Scope Γ (Obj β)}
    {z q x a s y : Γ → Obj β} (hz : Term v z) (hq : Simple v q) (hx : Term v x)
    (ha : Term v a) (hs : Term v s) (hy : Term v y) :
    SigmaTwo Mem v (fun w => Reply D R (z w) (q w) (x w) (a w) (s w) (y w)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have d := Term.last (v := v)
  have eq := hx.lift.simple.eq (Eval.simple_pair d.simple (Term.param (zeroObj h)).simple)
  have a0 := Bounded.eq (R := Mem) hs.lift (.param (zeroObj h))
  have b0 := Bounded.eq (R := Mem) hy.lift (.param (zeroObj h))
  have first := (SigmaOne.matrix (eq.conj (a0.conj b0))).strict.ex
  have i := (Term.last (v := Bind v)).lift.lift.lift.lift.lift
  have W := (Term.last (v := Bind (Bind v))).lift.lift.lift.lift
  have ν := (Term.last (v := Bind (Bind (Bind v)))).lift.lift.lift
  have B := (Term.last (v := Bind (Bind (Bind (Bind v))))).lift.lift
  have m := (Term.last (v := Bind (Bind (Bind (Bind (Bind v)))))).lift
  have F := Term.last (v := Bind (Bind (Bind (Bind (Bind (Bind v))))))
  have X := hx.lift.lift.lift.lift.lift.lift.lift
  have Z := hz.lift.lift.lift.lift.lift.lift.lift
  have S := hs.lift.lift.lift.lift.lift.lift.lift
  have Y := hy.lift.lift.lift.lift.lift.lift.lift
  have shape := X.simple.eq (simple_request d.lift.lift.lift.lift.lift.lift.simple i.simple
    W.simple ν.simple B.simple)
  have size := Issue.bounded_boost h l ν ha.lift.lift.lift.lift.lift.lift.lift m
  have token := Issue.simple_ticket i.simple W.simple m.simple hq.lift.lift.lift.lift.lift.lift.lift
  have fetch := Native5_simple (fetch_native D) Z.simple i.simple token S.simple F.simple
  have select : SigmaTwo Mem (Bind (Bind (Bind (Bind (Bind (Bind (Bind v)))))))
      (fun w => R w.1.1.2 w.2 (y w.1.1.1.1.1.1.1)) := by
    refine f.strict.subst (f := fun w : (((((((Γ × Obj β) × Obj β) × Obj β) × Obj β) × Obj β) ×
        Obj β) × Obj β) => ![w.1.1.2, w.2, y w.1.1.1.1.1.1.1]) ?_
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact B
    · exact F
    · exact Y
  exact first.disj ((SigmaOne.matrix shape).strict.conj
    ((SigmaOne.matrix size).strict.conj (fetch.strict.conj select))).ex.ex.ex.ex.ex.ex.ex

theorem reply_total (e : Presentation E) (f : Filter h l E R) (z Q : Obj β)
    (ok : LegalAt h κ E D.Lives z X a) : ∃ s Y, Reply D R z Q X a s Y := by
  rcases ok with ⟨data, rfl, _⟩ | ⟨data, i, W, ν, B, rfl, ok, ha, _⟩
  · exact ⟨_, _, .inl ⟨_, rfl, rfl, rfl⟩⟩
  · obtain ⟨m, g, _⟩ := Issue.boost_exists h l ok.2.2.1 ha
    have valid : Issue.Permitted h κ i W m := ⟨ok.1, ok.2.1, g.cut h l, g.pos h l⟩
    obtain ⟨s, F, b⟩ := fetch_total D (z := z) (data := Q) e valid
    obtain ⟨Y, y, _⟩ := (filter_exact D f b B).1
    exact ⟨s, Y, .inr ⟨data, i, W, ν, B, m, F, rfl, g, b, y⟩⟩

theorem reply_unique (e : Presentation E) (f : Filter h l E R) {Q Z : Obj β}
    (a₁ : Reply D R z Q X a s Y) (a₂ : Reply D R z Q X a t Z) : s = t ∧ Y = Z := by
  rcases a₁ with ⟨d, rfl, rfl, rfl⟩ | ⟨d, i, W, ν, B, m, F, rfl, g, b, y⟩
  · rcases a₂ with ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, eq, _⟩
    · exact ⟨rfl, rfl⟩
    · exact (blank_ne_request _ _ _ _ _ _ _ eq).elim
  · rcases a₂ with ⟨_, eq, _⟩ | ⟨_, _, _, _, _, _, _, eq, g', b', y'⟩
    · exact (blank_ne_request _ _ _ _ _ _ _ eq.symm).elim
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := request_inj.mp eq
      obtain rfl := g.unique g'
      obtain ⟨rfl, rfl⟩ := fetch_unique D e b b'
      exact ⟨rfl, (filter_exact D f b B).1.unique y y'⟩

def Full (R : Step β) (C : Checked β) (z n G O : Obj β) : Prop :=
  ∃ X a w s Y, O = output X s Y ∧ C z n G (Eval.pair X a) w ∧
    Reply D R z (payload n G w X a) X a s Y

theorem full_strict (f : Filter h l E R) (c : Certificate (Prescribe h κ E D.Lives P) C) :
    SigmaTwo Mem (coords 4) (fun v => Full D R C (v 0) (v 1) (v 2) (v 3)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have v := @Term.coord (Obj β) 4
  have X := (Term.last (v := coords (α := Obj β) 4)).lift.lift.lift.lift
  have a := (Term.last (v := Bind (coords (α := Obj β) 4))).lift.lift.lift
  have w := (Term.last (v := Bind (Bind (coords (α := Obj β) 4)))).lift.lift
  have s := (Term.last (v := Bind (Bind (Bind (coords (α := Obj β) 4))))).lift
  have Y := Term.last (v := Bind (Bind (Bind (Bind (coords (α := Obj β) 4)))))
  have z := (v 0).lift.lift.lift.lift.lift
  have n := (v 1).lift.lift.lift.lift.lift
  have G := (v 2).lift.lift.lift.lift.lift
  have eq := (v 3).lift.lift.lift.lift.lift.simple.eq (simple_output X.simple s.simple Y.simple)
  have proposal := Eval.simple_pair X.simple a.simple
  have check := (SigmaTwo.rejection (Native5_simple c.rejection z.simple n.simple G.simple
    proposal w.simple)).congr (fun _ => not_not)
  have Q := Eval.simple_pair n.simple (Eval.simple_pair G.simple (Eval.simple_pair w.simple proposal))
  exact ((SigmaOne.matrix eq).strict.conj (check.conj
    (reply_strict D f z Q X a s Y))).ex.ex.ex.ex.ex

theorem full_unique (e : Presentation E) (f : Filter h l E R)
    (c : Certificate (Prescribe h κ E D.Lives P) C)
    (g : Full D R C z n G X) (u : Full D R C z n G Y) : X = Y := by
  obtain ⟨_, _, _, _, _, rfl, a, b⟩ := g
  obtain ⟨_, _, _, _, _, rfl, p, q⟩ := u
  obtain ⟨eq, rfl⟩ := c.unique _ _ _ _ _ _ _ a p
  obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp eq
  obtain ⟨rfl, rfl⟩ := reply_unique D e f b q
  rfl

end

end OrdinalRecursion.Single
