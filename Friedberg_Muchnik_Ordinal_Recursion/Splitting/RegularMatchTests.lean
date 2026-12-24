module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularMatchSpec
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowSelect
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Splitting.RegularMatch

@[expose] public section

open Ordinal Order High Addresses Single

universe u
variable {β κ : Ordinal.{u}}

open Pairing
variable {E : Obj β → Obj β → Prop} {L : ObjRel4 β} {P : ObjRel4 β}

theorem within {h : IsSuccLimit β} {y : Obj β} (d : Domain h κ y) : Cut (projectum β) y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,j,hj,e,_⟩ := d
  exact mem_toZFSet_iff.mpr ⟨j,hj,e⟩

section Tests

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {b q z w : Γ → Obj β}

theorem bounded_packed (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (hb : Term v b) (hq : Term v q) (hz : Term v z) (hw : Term v w) :
    Bounded Mem v (fun s => Packed h (b s) (q s) (z s) (w s)) := by
  have hp := Matched.proper h l
  let P := point h hp
  let tag := point h ((tag_lt h).trans_le (projectum_le h))
  have i := Term.last (v := v)
  exact (Term.param P).simple.bex ((Term.param P).simple.bex
    ((bounded_reads h hp i.lift hb.lift.lift hq.lift.lift).conj
      ((bounded_reads h hp .last i.lift hz.lift.lift).conj
        (bounded_reads h hp hw.lift.lift .last (.param tag)))))

theorem bounded_located (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (hb : Term v b) (hq : Term v q) (hw : Term v w) :
    Bounded Mem v (fun s => Located h (b s) (q s) (w s)) :=
  (Term.param (point h (Matched.proper h l))).simple.bex
    (bounded_packed h l hb.lift hq.lift .last hw.lift)

theorem bounded_layer (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (hk : κ ≤ projectum β)
    (hw : Term v w) (hb : Term v b) :
    Bounded Mem v (fun s => Layer h κ (w s) (b s)) :=
  (Bounded.cut h (sigmaOneCof_le h) hb).conj
    ((Term.param (point h (hk.trans_lt (Matched.proper h l)))).simple.bex
    (bounded_located h l hb.lift .last hw.lift))

theorem bounded_row (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (hk : κ ≤ projectum β)
    (hw : Term v w) (hq : Term v q) :
    Bounded Mem v (fun s => Row h κ (w s) (q s)) :=
  (Bounded.cut h (hk.trans (projectum_le h)) hq).conj
    ((Term.param (point h (l.trans (Matched.proper h l)))).simple.bex
      (bounded_located h l .last hq.lift hw.lift))

theorem bounded_domain (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (hk : κ ≤ projectum β)
    (hw : Term v w) : Bounded Mem v (fun s => Domain h κ (w s)) :=
  (Term.param (point h (l.trans (Matched.proper h l)))).simple.bex
    (bounded_layer h l hk hw.lift .last)

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {x y q r g p : Γ → Obj β}

theorem bounded_list (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (hn : Term v r) (hb : Term v g) :
    Bounded Mem v (fun w => ListOK (r w) (g w)) := by
  let P := point h (Matched.proper h l)
  let T := point h (l.trans (Matched.proper h l))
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
    (bounded_tripleAt hb.lift.lift.lift j.lift.lift b.lift t)))
  have left := bounded_tripleAt hb.lift.lift.lift.lift.lift
    j.lift.lift.lift.lift b.lift.lift.lift t.lift.lift
  have right := bounded_tripleAt hb.lift.lift.lift.lift.lift j.lift.lift.lift.lift a.lift u
  have same := (Bounded.eq (R := Mem) b.lift.lift.lift a.lift).conj (.eq t.lift.lift u)
  exact (Bounded.cut h (projectum_le h) hn).conj (clean.conj (present.conj
    (.ball hn (.ball (.param P) (.ball (.param T) (.ball (.param P)
      (.ball (.param T) (left.implies (right.implies same)))))))))

theorem bounded_requestOK (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (hk : κ ≤ projectum β)
    (hi : Term v y) (hw : Term v q) (hn : Term v r) (hb : Term v g) :
    Bounded Mem v (fun w => RequestOK h κ (y w) (q w) (r w) (g w)) :=
  (Bounded.mem hi (.param (Decision.two h))).conj
    ((Bounded.ball hw (bounded_domain h l hk .last)).conj (bounded_list h l hn hb))

theorem limits_bad {h : IsSuccLimit β} (e : Presentation E)
    (m : Live h κ L) (hz : Term v x) (hi : Term v y) (hw : Term v q) (hn : Term v r)
    (hb : Term v g) (ha : Term v p) :
    SigmaOne Mem v (fun w => ¬ Limits E L (x w) (y w) (q w) (r w) (g w) (p w)) := by
  have j := (Term.last (v := v)).lift.lift.lift.lift
  have b := (Term.last (v := Bind v)).lift.lift.lift
  have t := (Term.last (v := Bind (Bind v))).lift.lift
  have u := (Term.last (v := Bind (Bind (Bind v)))).lift
  have X := Term.last (v := Bind (Bind (Bind (Bind v))))
  have pos := Bounded.mem (R := Mem) j hn.lift.lift.lift.lift.lift
  have slot := bounded_tripleAt hb.lift.lift.lift.lift.lift j b t
  have live := m.native.apply hz.lift.lift.lift.lift.lift hi.lift.lift.lift.lift.lift t X
  have sub := ((hw.lift.lift.lift.lift.lift.simple.meet u.simple).meet X.simple).ball
    (Bounded.mem .last ha.lift.lift.lift.lift.lift.lift)
  have err := (SigmaOne.matrix pos).conj ((SigmaOne.matrix slot).conj
    ((e.native.apply b u).conj (live.conj (SigmaOne.matrix sub.neg))))
  exact err.ex.ex.ex.ex.ex.congr
    (by intro w; simp only [Limits, not_forall, exists_prop])

theorem legal_strict (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (hk : κ ≤ projectum β)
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
    (Eval.simple_quintuple d.lift.lift.lift.lift.simple i.simple W.simple ν.simple B.simple)
  have valid := bounded_requestOK h l hk i W ν B
  have cut := Bounded.cut h (projectum_le h) ha.lift.lift.lift.lift.lift
  have lim := (SigmaTwo.rejection
    (limits_bad e m hz.lift.lift.lift.lift.lift i W ν B ha.lift.lift.lift.lift.lift)).congr
    (fun _ => not_not)
  exact first.disj ((SigmaOne.matrix shape).strict.conj ((SigmaOne.matrix valid).strict.conj
    ((SigmaOne.matrix cut).strict.conj lim))).ex.ex.ex.ex.ex

end Tests

def Prescribe (h : IsSuccLimit β) (κ : Ordinal.{u}) (E : Obj β → Obj β → Prop)
    (L : ObjRel4 β) (P : ObjRel4 β) (z n G Y : Obj β) : Prop :=
  ∃ X a, Y = Eval.pair X a ∧ P z n G X ∧ LegalAt h κ E L z X a

theorem prescribe_strict (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (hk : κ ≤ projectum β)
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

structure Prepared (h : IsSuccLimit β) (κ : Ordinal.{u}) (E : Obj β → Obj β → Prop)
    (L P F : ObjRel4 β) : Prop where
  rejection : Native4 Mem (fun z n G w => ¬F z n G w)
  sound : ∀ z n G w, F z n G w → Prescribe h κ E L P z n G (fst w)
  choose : ∀ z n G, (∃ Y, Prescribe h κ E L P z n G Y) → ∃! w, F z n G w

theorem prepare (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (hk : κ ≤ projectum β) (e : Presentation E) (m : Live h κ L) (p : Strict P) :
    ∃ F, Prepared h κ E L P F := by
  let R x y := Prescribe h κ E L P (fst x) (fst (snd x)) (snd (snd x)) y
  have t : StrictGraph Mem R := by
    have c := @Term.coord (Obj β) 2
    refine (prescribe_strict h l hk e m p).subst_simple (f := fun w : Fin 2 → Obj β =>
      ![fst (w 0), fst (snd (w 0)), snd (snd (w 0)), w 1]) ?_
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact simple_fst (c 0).simple
    · exact simple_fst (simple_snd (c 0).simple)
    · exact simple_snd (simple_snd (c 0).simple)
    · exact (c 1).simple
  obtain ⟨W,r,d,s⟩ := strict_select h t
  refine ⟨fun z n G w => W (Eval.triple z n G) w, ?_, ?_, ?_⟩
  · have c := @Term.coord (Obj β) 4
    exact r.on_simple (Eval.simple_pair (c 0).simple (Eval.simple_pair (c 1).simple (c 2).simple))
      (c 3).simple
  · intro z n G w f
    simpa only [R,Eval.triple,fst_pair,snd_pair] using d _ _ f
  · intro z n G b
    apply s
    simpa only [R,Eval.triple,fst_pair,snd_pair] using b

end

end OrdinalRecursion.Splitting.RegularMatch
