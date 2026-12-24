module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularBatchPrepare

@[expose] public section

namespace OrdinalRecursion.Splitting.RegularBatch

open Ordinal Order High Eval Batch

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  {E U : Obj β → Obj β → Prop} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L P F : ObjRel4 β} {z n G B a b x t W j i k Q X Y R w S K r : Obj β}
  {T : Ordinal.{u} → Ordinal.{u}}

noncomputable def cmd (w : Obj β) := fst (fst w)
noncomputable def bound (w : Obj β) := field 1 (fst w)
noncomputable def slots (w : Obj β) := tripleTail (fst w)

noncomputable def book (h : IsSuccLimit β) (n G w : Obj β) :=
  record (cmd w) (zeroObj h) (bound w) (triple n G w) (slots w) w

def Installed (h : IsSuccLimit β) (F : ObjRel4 β) (z n G X : Obj β) :=
  F z n G (snd X) ∧ X = book h n G (snd X)

theorem install (f : F z n G w) : Installed h F z n G (book h n G w) := by
  rw [Installed, show snd (book h n G w) = w from snd_pair _ _]
  exact ⟨f, rfl⟩

theorem unpack (q : Installed h F z n G (record B r b K S w)) :
    F z n G w ∧ B = cmd w ∧ r = zeroObj h ∧ b = bound w ∧ K = triple n G w ∧ S = slots w := by
  rw [Installed, show snd (record B r b K S w) = w from snd_pair _ _] at q
  obtain ⟨e, a, c, s, t, _⟩ := record_inj.mp q.2
  exact ⟨q.1, e, a, c, s, t⟩

def Reached (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (E : Obj β → Obj β → Prop) (F : ObjRel4 β) (z n G : Obj β) :=
  Cut (kappa β) n ∧ NameRule.Pass (RecordRule.ByName E (Installed h F z))
    (point h (Matched.proper h l)) n G

theorem record_iff (e : Presentation E) :
    RecordRule.Record (point h (Matched.proper h l)) E (Installed h F z) n X ↔
    ∃ G, Reached h l E F z n G ∧ Installed h F z n G X := by
  constructor
  · rintro ⟨k,⟨hn,G,v,Y,a,r⟩,b⟩
    obtain rfl := e.list.single _ _ _ b a
    exact ⟨G,⟨hn,v⟩,r⟩
  · rintro ⟨G,⟨hn,v⟩,r⟩
    obtain ⟨k,g,_⟩ := e.inverse X
    exact ⟨k,⟨hn,G,v,X,g,r⟩,g⟩

namespace Plan

variable (c : Plan h Rq Rs L P F)
include c

theorem rejection : Native4 Mem (fun z n G X => ¬ Installed h F z n G X) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := @Term.coord (Obj β) 4
  have w := simple_snd (t 3).simple
  have g := c.reject.on_simple (t 0).simple (t 1).simple (t 2).simple w
  have u := simple_fst w
  have k := simple_triple (t 1).simple (t 2).simple w
  have v := simple_quintuple (simple_fst u) (Term.param (zeroObj h)).simple
    (simple_field 1 u) k (simple_snd (simple_snd u))
  have b := (t 3).simple.eq (simple_pair v w)
  exact (g.disj (.matrix b.neg)).congr fun _ => by
    simp only [Installed,book,record,cmd,bound,slots,tripleTail,not_and_or]

theorem unique (a : Installed h F z n G X) (b : Installed h F z n G Y) : X = Y :=
  a.2.trans ((congrArg (book h n G) (c.single _ _ _ _ _ a.1 b.1)).trans b.2.symm)

theorem rule (e : Presentation E) (z : Obj β) :
    NameRule (RecordRule.ByName E (Installed h F z)) :=
  RecordRule.rule h e (c.rejection.apply (.param z) (.coord 0) (.coord 1) (.coord 2))
    (fun _ _ _ _ => c.unique)

theorem install_iff (z n G : Obj β) :
    (∃ X, Installed h F z n G X) ↔ ∃ B, P z n G B ∧ Prepared B :=
  (show (∃ X, Installed h F z n G X) ↔ ∃ w, F z n G w from
    ⟨fun ⟨_, q⟩ => ⟨_, q.1⟩, fun ⟨_, f⟩ => ⟨_, install f⟩⟩).trans (c.step _ _ _)

theorem shape (hd : projectumCof β = projectum β) (T : Ordinal.{u} → Ordinal.{u})
    (a : Installed h F z n G X) : ∃ B r χ K S w,
    X = record B r χ K S w ∧ P z n G B ∧ Prepared B ∧ Cut (projectumCof β) r ∧
    (theta β ≤ projectumCof β → r = zeroObj h) ∧ Cut (projectum β) χ ∧ Mem (fst B) χ ∧
    (projectumCof β < theta β → Graph (projectumCof β) T r χ) := by
  obtain ⟨f, b, v, _⟩ := c.valid _ _ _ _ a.1
  have le := (theta_le h (names h)).trans hd.ge
  exact ⟨_, _, _, _, _, _, a.2, f, b, zero_index h, fun _ => rfl, v.1, v.2.1,
    fun e => (le.not_gt e).elim⟩

open Decision TableCheck

theorem byName_bad (e : Presentation E) :
    Native4 Mem (fun z n G k => ¬ RecordRule.ByName E (Installed h F z) n G k) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have v := @Term.coord (Obj β) 4
  have no := (e.native.apply (v 3).lift .last).conj
    (c.rejection.apply (v 0).lift (v 1).lift (v 2).lift .last)
  have out := Bounded.cut h (projectum_le h) (v 3)
  refine ((SigmaOne.matrix out.neg).disj no.ex).congr ?_
  intro w
  constructor
  · rintro (m | ⟨X, r, b⟩) ⟨Y, g, p⟩
    · exact m (e.list.domain _ _ g)
    · exact b (e.list.single _ _ _ g r ▸ p)
  · intro bad
    by_cases m : Cut (projectum β) (w 3)
    · obtain ⟨y, p, _⟩ := e.total _ m
      exact .inr ⟨_, p, fun r => bad ⟨_, p, r⟩⟩
    · exact .inl m

theorem reached_bad (e : Presentation E) (l : sigmaOneCof β < projectum β) :
    Native3 Mem (fun z n G => ¬Reached h l E F z n G) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  let p := point h (Matched.proper h l)
  have v := @Term.coord (Obj β) 3
  have x := (Term.last (v := coords (α := Obj β) 3)).lift
  have k := Term.last (v := Bind (coords (α := Obj β) 3))
  have small := Bounded.cut h ((kappa_spec h).1.trans (projectum_le h)) (v 1)
  have shape := (bounded_relationOn (v 1) (.param p) (v 2)).conj
    (covered_bounded (v 1) (.param p) (v 2))
  have row := Bounded.rowAt (v 2).lift.lift x k
  have fail := (c.byName_bad e).on_simple (v 0).lift.lift.simple x.simple
    (simple_cut x.simple (v 2).lift.lift.simple) k.simple
  refine ((SigmaOne.matrix small.neg).disj ((SigmaOne.matrix shape.neg).disj
    ((SigmaOne.matrix row).conj fail).ex.ex)).congr ?_
  intro w
  simp only [p, Reached, NameRule.Pass, not_and_or, not_forall, exists_prop]

end Plan

end OrdinalRecursion.Splitting.RegularBatch
