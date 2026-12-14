module

public import Friedberg_Muchnik_Ordinal_Recursion.PairCertified
public import Friedberg_Muchnik_Ordinal_Recursion.PairFirst
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Single

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β κ : Ordinal.{u}} {E : Obj β → Obj β → Prop} {U : Obj β → Obj β → Prop}
  {h : IsSuccLimit β} {l : CofBelow β} {hk : κ < projectum β}
  {L : LiveMap β} {P : Instruction β} {C : Checked β}
  {z n G X Y W V j i a b t s B ν H F w u : Obj β}

section Tests

variable {Γ : Type (u+1)} {v : Scope Γ (Obj β)}
  {x y q r g p : Γ → Obj β}

theorem simple_request (hd : Simple v x) (hi : Simple v y) (hw : Simple v q)
    (hn : Simple v r) (hb : Simple v g) :
    Simple v (fun w => request (x w) (y w) (q w) (r w) (g w)) :=
  Eval.simple_pair hd (Eval.simple_pair hi (Eval.simple_pair hw (Eval.simple_pair hn hb)))

theorem simple_output (hc : Simple v x) (hs : Simple v y) (hy : Simple v q) :
    Simple v (fun w => output (x w) (y w) (q w)) :=
  Eval.simple_pair hc (Eval.simple_pair hs hy)

theorem bounded_list (h : IsSuccLimit β) (l : CofBelow β) (hn : Term v r) (hb : Term v g) :
    Bounded Mem v (fun w => ListOK (r w) (g w)) := by
  let P := point h (l.proper h)
  let T := point h (l.1.trans (l.proper h))
  have j := Term.last (v := v)
  have b := Term.last (v := Bind v)
  have t := Term.last (v := Bind (Bind v))
  have a := Term.last (v := Bind (Bind (Bind v)))
  have u := Term.last (v := Bind (Bind (Bind (Bind v))))
  have eq := j.lift.lift.lift.simple.eq
    (Eval.simple_pair b.lift.lift.simple (Eval.simple_pair t.lift.simple a.simple))
  have clean := Bounded.ball hb (hn.lift.simple.bex
    ((Term.param P).simple.bex ((Term.param T).simple.bex eq)))
  have present := Bounded.ball hn ((Term.param P).simple.bex ((Term.param T).simple.bex
    (bounded_slot hb.lift.lift.lift j.lift.lift b.lift t)))
  have left := bounded_slot hb.lift.lift.lift.lift.lift j.lift.lift.lift.lift b.lift.lift.lift t.lift.lift
  have right := bounded_slot hb.lift.lift.lift.lift.lift j.lift.lift.lift.lift a.lift u
  have same := (Bounded.eq (R := Mem) b.lift.lift.lift a.lift).conj (.eq t.lift.lift u)
  exact (Bounded.cut h (projectum_le h) hn).conj (clean.conj (present.conj
    (.ball hn (.ball (.param P) (.ball (.param T) (.ball (.param P)
      (.ball (.param T) (left.implies (right.implies same)))))))))

theorem bounded_requestOK (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β)
    (hi : Term v y) (hw : Term v q) (hn : Term v r) (hb : Term v g) :
    Bounded Mem v (fun w => RequestOK h κ (y w) (q w) (r w) (g w)) :=
  (Bounded.mem hi (.param (Decision.two h))).conj
    ((Bounded.ball hw (bounded_domain h l hk .last)).conj (bounded_list h l hn hb))

theorem limits_bad (h : IsSuccLimit β) (l : CofBelow β) (e : Presentation E)
    (m : Live h κ L) (hz : Term v x) (hi : Term v y) (hw : Term v q) (hn : Term v r)
    (hb : Term v g) (ha : Term v p) :
    SigmaOne Mem v (fun w => ¬ Limits E L (x w) (y w) (q w) (r w) (g w) (p w)) := by
  have j := (Term.last (v := v)).lift.lift.lift.lift
  have b := (Term.last (v := Bind v)).lift.lift.lift
  have t := (Term.last (v := Bind (Bind v))).lift.lift
  have u := (Term.last (v := Bind (Bind (Bind v)))).lift
  have X := Term.last (v := Bind (Bind (Bind (Bind v))))
  have pos := Bounded.mem (R := Mem) j hn.lift.lift.lift.lift.lift
  have slot := bounded_slot hb.lift.lift.lift.lift.lift j b t
  have live := m.native.apply hz.lift.lift.lift.lift.lift hi.lift.lift.lift.lift.lift t X
  have long := Simple.longEnough h l
    ((hw.lift.lift.lift.lift.lift.simple.meet u.simple).meet X.simple)
    ha.lift.lift.lift.lift.lift.simple
  have err := (SigmaOne.matrix pos).conj ((SigmaOne.matrix slot).conj
    ((e.native.apply b u).conj (live.conj (SigmaOne.matrix long))))
  exact err.ex.ex.ex.ex.ex.congr
    (by intro w; simp only [Limits, not_forall, not_not, exists_prop])

theorem legal_strict (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β)
    (e : Presentation E) (m : Live h κ L) (hz : Term v x) (hc : Term v y) (ha : Term v q) :
    SigmaTwo Mem v (fun w => LegalAt h κ E L (x w) (y w) (q w)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have d := Term.last (v := v)
  have i := (Term.last (v := Bind v)).lift.lift.lift
  have W := (Term.last (v := Bind (Bind v))).lift.lift
  have ν := (Term.last (v := Bind (Bind (Bind v)))).lift
  have B := Term.last (v := Bind (Bind (Bind (Bind v))))
  have eq := hc.lift.simple.eq (Eval.simple_pair d.simple (Term.param (zeroObj h)).simple)
  have a0 := Bounded.eq (R := Mem) ha.lift (.param (zeroObj h))
  have first := (SigmaOne.matrix (eq.conj a0)).strict.ex
  have shape := hc.lift.lift.lift.lift.lift.simple.eq
    (simple_request d.lift.lift.lift.lift.simple i.simple W.simple ν.simple B.simple)
  have valid := bounded_requestOK h l hk i W ν B
  have cut := Bounded.cut h (projectum_le h) ha.lift.lift.lift.lift.lift
  have lim := (SigmaTwo.rejection
    (limits_bad h l e m hz.lift.lift.lift.lift.lift i W ν B ha.lift.lift.lift.lift.lift)).congr
    (fun _ => not_not)
  exact first.disj ((SigmaOne.matrix shape).strict.conj ((SigmaOne.matrix valid).strict.conj
    ((SigmaOne.matrix cut).strict.conj lim))).ex.ex.ex.ex.ex

end Tests

def Prescribe (h : IsSuccLimit β) (κ : Ordinal.{u}) (E : Obj β → Obj β → Prop)
    (L : LiveMap β) (P : Instruction β) (z n G Y : Obj β) : Prop :=
  ∃ X a, Y = Eval.pair X a ∧ P z n G X ∧ LegalAt h κ E L z X a

theorem prescribe_strict (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β)
    (e : Presentation E) (m : Live h κ L) (p : Strict P) :
    SigmaTwo Mem (coords 4) (fun w => Prescribe h κ E L P (w 0) (w 1) (w 2) (w 3)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := @Term.coord (Obj β) 4
  have x := (Term.last (v := coords (α := Obj β) 4)).lift
  have eq := (t 3).lift.lift.simple.eq (Eval.simple_pair x.simple Term.last.simple)
  have inst : SigmaTwo Mem (Bind (Bind (coords 4)))
      (fun w => P (w.1.1 0) (w.1.1 1) (w.1.1 2) w.1.2) := by
    refine p.strict.subst (f := fun w : ((Fin 4 → Obj β) × Obj β) × Obj β =>
      ![w.1.1 0, w.1.1 1, w.1.1 2, w.1.2]) ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact (t 0).lift.lift
    · exact (t 1).lift.lift
    · exact (t 2).lift.lift
    · exact x
  exact ((SigmaOne.matrix eq).strict.conj (inst.conj
    (legal_strict h l hk e m (t 0).lift.lift x .last))).ex.ex

theorem prescription (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β)
    (e : Presentation E) (m : Live h κ L) (p : Strict P) :
    ∃ C, Certificate (Prescribe h κ E L P) C :=
  certificate h l e (prescribe_strict h l hk e m p)

theorem prescribed (p : Certificate (Prescribe h κ E L P) C)
    (f : C z n G (Eval.pair X a) w) : P z n G X ∧ LegalAt h κ E L z X a := by
  obtain ⟨_, _, eq, r, q⟩ := p.sound _ _ _ _ _ f
  obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp eq
  exact ⟨r, q⟩

end

end OrdinalRecursion.Single
