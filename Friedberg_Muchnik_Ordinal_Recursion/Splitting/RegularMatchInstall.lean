module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularMatchReply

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

noncomputable def cmd (w : Obj β) := fst (fst w)
noncomputable def side (w : Obj β) := field 1 (cmd w)
noncomputable def ticket (n G w : Obj β) :=
  triple (field 2 (cmd w)) (snd (fst w)) (triple n G w)

noncomputable def book (h : IsSuccLimit β) (w R : Obj β) : Obj β := by
  classical
  exact if snd (cmd w) = zeroObj h then pairTriple (cmd w) (zeroObj h) (zeroObj h) w
    else pairTriple (cmd w) (fst R) (snd R) w

theorem book_snd : snd (book h w R) = w := by
  unfold book
  split <;> exact snd_pair _ _

def Result (D : Engine h l hk E U) (z n G w R : Obj β) :=
  D.Reply (pair (side w) z) (ticket n G w) R

def Installed (D : Engine h l hk E U) (F : ObjRel4 β) (z n G X : Obj β) :=
  F z n G (snd X) ∧ ∀ R, D.Result z n G (snd X) R → X = book h (snd X) R

theorem result_total (D : Engine h l hk E U) (z n G w : Obj β) :
    ∃! R, D.Result z n G w R := D.reply_total _ _

theorem install (a : F z n G w) (r : D.Result z n G w R) :
    D.Installed F z n G (book h w R) := by
  rw [Installed,book_snd]
  exact ⟨a,fun _ b => congrArg (book h w) ((D.result_total _ _ _ _).unique r b)⟩

theorem unpack_install (a : D.Installed F z n G X) :
    ∃ w R, X = book h w R ∧ F z n G w ∧ D.Result z n G w R := by
  obtain ⟨R,r,_⟩ := D.result_total z n G (snd X)
  exact ⟨_,R,a.2 _ r,a.1,r⟩

theorem simple_ticket {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c : Γ → Obj β}
    (u : Simple v a) (t : Simple v b) (p : Simple v c) :
    Simple v (fun w => ticket (a w) (b w) (c w)) :=
  simple_triple (simple_field 2 (simple_fst (simple_fst p))) (simple_snd (simple_fst p))
    (simple_triple u t p)

theorem bounded_book {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c : Γ → Obj β}
    (u : Simple v a) (t : Simple v b) (p : Simple v c) :
    Bounded Mem v (fun w => a w = book h (b w) (c w)) := by
  have C := simple_fst (simple_fst t)
  have n := (Term.param (zeroObj h)).simple (v:=v)
  have test := (simple_snd C).eq n
  have x := u.eq (simple_pair (simple_triple C n n) t)
  have y := u.eq (simple_pair (simple_triple C (simple_fst p) (simple_snd p)) t)
  refine ((test.conj x).disj (test.neg.conj y)).congr ?_
  intro w
  unfold book
  split <;> simp_all only [cmd, true_and,not_true_eq_false,false_and,or_false,not_false_eq_true,
    false_or,pairTriple]

variable (c : Prepared h κ E D.Lives P F)

include c

theorem rejection : Native4 Mem (fun z n G X => ¬D.Installed F z n G X) := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := @Term.coord (Obj β) 4
  have w := simple_snd (t 3).simple
  have bad := c.rejection.on_simple (t 0).simple (t 1).simple (t 2).simple w
  have p := simple_field 1 (simple_fst (simple_fst w))
  have a := D.reply_native.on_simple (simple_pair p.lift (t 0).lift.simple)
    (simple_ticket (t 1).lift.simple (t 2).lift.simple w.lift) Term.last.simple
  have e := bounded_book (h:=h) (t 3).lift.simple w.lift Term.last.simple
  exact (bad.disj (a.conj (.matrix e.neg)).ex).congr fun _ => by
    simp only [Installed,Result,side,cmd,not_and_or,not_forall,exists_prop]

theorem install_single (a : D.Installed F z n G X) (b : D.Installed F z n G Y) : X = Y := by
  obtain ⟨w,R,rfl,u,v⟩ := unpack_install a
  obtain ⟨w',R',rfl,g,d⟩ := unpack_install b
  obtain rfl := (c.choose _ _ _ ⟨_,c.sound _ _ _ _ u⟩).unique u g
  obtain rfl := (D.result_total _ _ _ _).unique v d
  rfl

theorem rule (z : Obj β) : NameRule (RecordRule.ByName E (D.Installed F z)) :=
  RecordRule.rule h D.names ((rejection c).apply (.param z) (.coord 0) (.coord 1) (.coord 2))
    (fun _ _ _ _ => install_single c)

theorem valid (u : F z n G w) :
    P z n G (cmd w) ∧ LegalAt h κ E D.Lives z (cmd w) (snd (fst w)) := by
  obtain ⟨Y,a,e,q,t⟩ := c.sound _ _ _ _ u
  rw [cmd,e,fst_pair,snd_pair]
  exact ⟨q,t⟩

theorem step (z n G : Obj β) :
    (∃ X, D.Installed F z n G X) ↔ ∃ Y, P z n G Y ∧ Legal h κ E D.Lives z Y := by
  constructor
  · rintro ⟨X,x⟩
    have v := valid c x.1
    exact ⟨_,v.1,_,v.2⟩
  · rintro ⟨Y,p,a,u⟩
    obtain ⟨w,f,_⟩ := c.choose z n G ⟨_,Y,a,rfl,p,u⟩
    obtain ⟨R,r,_⟩ := D.result_total z n G w
    exact ⟨_,install f r⟩

theorem shape (a : D.Installed F z n G X) : ∃ C s Y w,
    X = pairTriple C s Y w ∧ P z n G C ∧ Legal h κ E D.Lives z C ∧
    (∀ data, C = blank h data → s = zeroObj h ∧ Y = zeroObj h) := by
  obtain ⟨w,R,rfl,g,_⟩ := unpack_install a
  obtain ⟨u,v⟩ := valid c g
  unfold book
  split
  · exact ⟨_,_,_,_,rfl,u,⟨_,v⟩,fun _ _ => ⟨rfl,rfl⟩⟩
  · rename_i no
    exact ⟨_,_,_,_,rfl,u,⟨_,v⟩,fun _ eq => (no (by rw [eq,blank,snd_pair])).elim⟩

end Engine

end

end OrdinalRecursion.Splitting.RegularMatch
