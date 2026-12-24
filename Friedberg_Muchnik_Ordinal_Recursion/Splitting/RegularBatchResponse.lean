module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularBatchGenuine
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularMatchReply

@[expose] public section

namespace OrdinalRecursion.Splitting.RegularBatch

open Ordinal Order High Eval Batch

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  {E U : Obj β → Obj β → Prop} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L P F : ObjRel4 β} {z n G B a b x t W j i k Q X Y R w S K r : Obj β}
  {T : Ordinal.{u} → Ordinal.{u}}

abbrev Machine (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (E U : Obj β → Obj β → Prop) :=
  RegularMatch.Engine h l (le_refl (projectum β)) E U

variable (D : Machine h l E U) {y : Obj β}

def Respond (Rq : ObjRel5 β) (z X j Y : Obj β) :=
  ∃ i W R, Rq (fst (fst X)) j (field 1 (fst X)) i W ∧
    D.Reply (pair i z) (ticket W (field 2 (fst X)) (field 3 (fst X)) j) R ∧ Y = snd R

theorem respond_native (p : Programs h Rq Rs V) : Native4 Mem (Respond D Rq) := by
  have c := @Term.coord (Obj β) 4
  have x := simple_fst (c 1).lift.lift.lift.simple
  have i := (Term.last (v := coords (α := Obj β) 4)).lift.lift.simple
  have W := (Term.last (v := Bind (coords (α := Obj β) 4))).lift.simple
  have j := (c 2).lift.lift.lift.simple
  have q := Single.native5_simple p.request (simple_fst x) j (simple_field 1 x) i W
  have t := simple_triple W (simple_field 2 x) (simple_pair (simple_field 3 x) j)
  have d := D.reply_native.on_simple (simple_pair i (c 0).lift.lift.lift.simple) t Term.last.simple
  have u := (c 3).lift.lift.lift.simple.eq (simple_snd Term.last.simple)
  exact (q.conj (d.conj (.matrix u))).ex.ex.ex

theorem respond_iff :
    Respond D Rq z (record B r b K S w) j Y ↔
    ∃ i W R, Rq B j r i W ∧ D.Reply (pair i z) (ticket W b K j) R ∧ Y = snd R := by
  simp only [Respond, record, quintuple, field, fst_pair, snd_pair]

theorem respond (q : Rq B j r i W) (f : D.Reply (pair i z) (ticket W b K j) R) :
    Respond D Rq z (record B r b K S w) j (snd R) :=
  (respond_iff D).mpr ⟨_, _, _, q, f, rfl⟩

theorem respond_unique (p : Programs h Rq Rs V) (pr : Prepared B) (m : Mem j (fst B))
    (c : Cut (projectumCof β) r) (q : Rq B j r i W)
    (f : D.Reply (pair i z) (ticket W b K j) R)
    (g : Respond D Rq z (record B r b K S w) j Y) : Y = snd R := by
  obtain ⟨i', W', R', q', d, rfl⟩ := (respond_iff D).mp g
  obtain ⟨rfl, rfl⟩ := p.request_unique _ _ _ _ _ _ _ pr m c q q'
  exact congrArg snd ((D.reply_total _ _).unique d f)

theorem reply_below (g : Respond D Rq z X j Y) (d : Mem y Y) :
    Cut (projectum β) y := by
  obtain ⟨i, W, R, _, f, rfl⟩ := g
  obtain ⟨_, _, _, _, v, a⟩ := D.reply_info f
  exact RegularMatch.within (D.domain v (D.edge v ((a y).mp d)).1)

def Missing (Rq : ObjRel5 β) (z X i y : Obj β) :=
  ∃ j W Y, Mem j (fst (fst (fst X))) ∧ Rq (fst (fst X)) j (field 1 (fst X)) i W ∧
    Respond D Rq z X j Y ∧ Mem y Y

theorem missing_native (p : Programs h Rq Rs V) : Native4 Mem (Missing D Rq) := by
  have c := @Term.coord (Obj β) 4
  have x := simple_fst (c 1).lift.lift.lift.simple
  have j := (Term.last (v := coords (α := Obj β) 4)).lift.lift
  have W := (Term.last (v := Bind (coords (α := Obj β) 4))).lift
  have m := j.simple.mem (simple_fst (simple_fst x))
  have q := Single.native5_simple p.request (simple_fst x) j.simple (simple_field 1 x)
    (c 2).lift.lift.lift.simple W.simple
  have a := (respond_native D p).apply (c 0).lift.lift.lift (c 1).lift.lift.lift j .last
  exact ((SigmaOne.matrix m).conj (q.conj (a.conj
    (.matrix (.mem (c 3).lift.lift.lift .last))))).ex.ex.ex

theorem missing_iff :
    Missing D Rq z (record B r b K S w) i y ↔
    Omitted Rq (Respond D Rq z) (record B r b K S w) i y := by
  constructor
  · intro m
    unfold Missing at m
    rw [show fst (fst (record B r b K S w)) = B from by
      rw [record, quintuple, fst_pair, fst_pair],
      show field 1 (fst (record B r b K S w)) = r from by
        rw [record, quintuple, fst_pair, field, field, snd_pair, fst_pair]] at m
    obtain ⟨j, W, Y, d, q, g, u⟩ := m
    exact ⟨_, _, _, _, _, _, j, W, Y, rfl, d, q, g, u⟩
  · rintro ⟨_, _, _, _, _, _, j, W, Y, d, m, q, g, u⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := record_inj.mp d
    refine ⟨j, W, Y, ?_, ?_, g, u⟩
    · simpa only [record, quintuple, fst_pair] using m
    · simpa only [record, quintuple, field, fst_pair, snd_pair] using q

def Valid (X : Obj β) := Prepared (fst (fst X)) ∧ Cut (projectumCof β) (field 1 (fst X))

theorem bounded_valid (h : IsSuccLimit β)
    {Γ : Type (u+1)} {v : Scope Γ (Obj β)} {x : Γ → Obj β}
    (u : Simple v x) : Bounded Mem v (fun w => Valid (x w)) := by
  have k := simple_fst u
  have b := simple_fst k
  have e := b.eq (simple_pair (simple_fst b) (simple_snd b))
  have t := Long.simple_cut h ((width_le h).trans (projectum_le h)) (simple_fst b)
  have r := Long.simple_cut h ((projectumCof_le h).trans (projectum_le h)) (simple_field 1 k)
  exact (e.conj t).conj r

def Previous (Rq : ObjRel5 β) (z G i y : Obj β) :=
  y = oneObj h ∨ ∃ t X, Single.Prior E G t X ∧ Valid X ∧ Missing D Rq z X i y

theorem previous_native (p : Programs h Rq Rs V) : Native4 Mem (Previous D Rq) := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := @Term.coord (Obj β) 4
  have m := (Term.last (v := coords (α := Obj β) 4)).lift
  have a := (Single.prior_native D.names).apply (t 1).lift.lift m .last
  have g := (missing_native D p).apply (t 0).lift.lift .last (t 2).lift.lift (t 3).lift.lift
  have q := bounded_valid h (Term.last (v := Bind (coords (α := Obj β) 4))).simple
  exact (SigmaOne.matrix (.eq (t 3) (.param (oneObj h)))).disj
    (a.conj ((SigmaOne.matrix q).conj g)).ex.ex

theorem earlier (c : Plan h Rq Rs D.Lives P F) (p : Reached h l E F z n G) :
    Previous D Rq z G i y ↔ y = oneObj h ∨
      ∃ m X, Single.Prior E G m X ∧ Omitted Rq (Respond D Rq z) X i y := by
  apply or_congr_right
  refine exists_congr fun j => exists_congr fun X => and_congr_right fun a => ?_
  obtain ⟨k, q, e⟩ := a
  obtain ⟨Y, f, g⟩ := p.2.2 j k q
  obtain rfl := D.names.list.single _ _ _ e f
  have v : Valid X := by
    obtain ⟨_, b, _⟩ := c.valid _ _ _ _ g.1
    rw [g.2]
    simp only [Valid, book, record, quintuple, field, fst_pair, snd_pair]
    exact ⟨b, zero_index h⟩
  rw [and_iff_right v, g.2]
  exact missing_iff D

end OrdinalRecursion.Splitting.RegularBatch
