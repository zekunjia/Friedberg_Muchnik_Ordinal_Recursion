module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularMatchInstall

namespace OrdinalRecursion.Splitting.RegularMatch

@[expose] public section

open Ordinal Order High Addresses Single

universe u
variable {β κ : Ordinal.{u}}

open Matched NativeRun Tame Eval

variable {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β} {hk : κ ≤ projectum β}
  {E U : Obj β → Obj β → Prop}

namespace Engine

variable {D : Engine h l hk E U} {P F : ObjRel4 β}
  {n G z t s H R V L q Q r y x M N W b i X Y w ν B data : Obj β}

open Decision TableCheck

def Reached (D : Engine h l hk E U) (F : ObjRel4 β) (z n G : Obj β) :=
  Cut (kappa β) n ∧ NameRule.Pass (RecordRule.ByName E (D.Installed F z)) (carrier h l) n G

theorem occurs_iff : RecordRule.Record (carrier h l) E (D.Installed F z) n X ↔
    ∃ G, D.Reached F z n G ∧ D.Installed F z n G X := by
  constructor
  · rintro ⟨k,⟨hn,G,v,Y,a,r⟩,b⟩
    obtain rfl := D.names.list.single _ _ _ b a
    exact ⟨G,⟨hn,v⟩,r⟩
  · rintro ⟨G,⟨hn,v⟩,r⟩
    obtain ⟨k,g,_⟩ := D.names.inverse X
    exact ⟨k,⟨hn,G,v,X,g,r⟩,g⟩

noncomputable def issue (n G w : Obj β) := pair (side w) (ticket n G w)

noncomputable def proofOf (x : Obj β) := snd (snd (snd (snd (snd x))))

def Real (D : Engine h l hk E U) (F : ObjRel4 β) (z n G w : Obj β) :=
  D.Reached F z n G ∧ F z n G w ∧ snd (cmd w) ≠ zeroObj h

def Genuine (D : Engine h l hk E U) (F : ObjRel4 β) (z x : Obj β) :=
  x = issue (field 3 x) (field 4 x) (proofOf x) ∧
    D.Real F z (field 3 x) (field 4 x) (proofOf x)

theorem genuine : D.Genuine F z (issue n G w) ↔ D.Real F z n G w := by
  simp only [Genuine,issue,ticket,triple,field,proofOf,fst_pair,snd_pair,true_and]

variable (c : Prepared h κ E D.Lives P F)
include c

theorem installed_names_bad :
    Native4 Mem (fun z n G k => ¬RecordRule.ByName E (D.Installed F z) n G k) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have v := @Term.coord (Obj β) 4
  have no := (D.names.native.apply (v 3).lift .last).conj
    ((rejection c).apply (v 0).lift (v 1).lift (v 2).lift .last)
  have out := Bounded.cut h (projectum_le h) (v 3)
  refine ((SigmaOne.matrix out.neg).disj no.ex).congr ?_
  intro w
  constructor
  · rintro (m | ⟨X, r, b⟩) ⟨Y, g, p⟩
    · exact m (D.names.list.domain _ _ g)
    · exact b (D.names.list.single _ _ _ g r ▸ p)
  · intro bad
    by_cases m : Cut (projectum β) (w 3)
    · obtain ⟨y, p, _⟩ := D.names.total _ m
      exact .inr ⟨_, p, fun r => bad ⟨_, p, r⟩⟩
    · exact .inl m

theorem reached_bad :
    Native3 Mem (fun z n G => ¬D.Reached F z n G) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  let p := carrier h l
  have v := @Term.coord (Obj β) 3
  have x := (Term.last (v := coords (α := Obj β) 3)).lift
  have k := Term.last (v := Bind (coords (α := Obj β) 3))
  have small := Bounded.cut h ((kappa_spec h).1.trans (projectum_le h)) (v 1)
  have shape := (bounded_relationOn (v 1) (.param p) (v 2)).conj
    (covered_bounded (v 1) (.param p) (v 2))
  have row := Bounded.rowAt (v 2).lift.lift x k
  have fail := (installed_names_bad c).on_simple (v 0).lift.lift.simple x.simple
    (simple_cut x.simple (v 2).lift.lift.simple) k.simple
  refine ((SigmaOne.matrix small.neg).disj ((SigmaOne.matrix shape.neg).disj
    ((SigmaOne.matrix row).conj fail).ex.ex)).congr ?_
  intro w
  simp only [p, Reached, NameRule.Pass, not_and_or, not_forall, exists_prop]

theorem genuine_bad : Native2 Mem (fun z x => ¬D.Genuine F z x) := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have x := (@Term.coord (Obj β) 2 1).simple
  have z := (@Term.coord (Obj β) 2 0).simple
  have n := simple_field 3 x
  have g := simple_field 4 x
  have w := simple_snd (simple_snd (simple_snd (simple_snd (simple_snd x))))
  have j := simple_fst (simple_fst w)
  have t := x.eq (simple_pair (simple_field 1 j) (simple_ticket n g w))
  have r := (reached_bad c).on_simple z n g
  have k := c.rejection.on_simple z n g w
  have b := (simple_snd j).eq (Term.param (zeroObj h)).simple
  refine ((SigmaOne.matrix t.neg).disj (r.disj (k.disj (.matrix b)))).congr ?_
  intro u
  simp only [Genuine,issue,Real,side,cmd,proofOf,not_and_or,ne_eq,not_not]

theorem real_info (m : D.Real F z n G w) :
    ∃ data i W ν B, cmd w = quintuple data i W ν B ∧ RequestOK h κ i W ν B ∧
      Cut (projectum β) (snd (fst w)) ∧ Limits E D.Lives z i W ν B (snd (fst w)) := by
  rcases (valid c m.2.1).2 with ⟨_,e,_⟩|p
  · exact (m.2.2 (by rw [e,blank,snd_pair])).elim
  · exact p

end Engine

end

end OrdinalRecursion.Splitting.RegularMatch
