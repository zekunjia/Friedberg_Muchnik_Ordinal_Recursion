module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.BalanceProtection
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Ready

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Balance

open Ordinal Order High Coding Visit Eval Schedule

universe u

variable {Γ : Type (u + 1)} {σ : Scope Γ (Obj height.{u})}
  {A X Y Z K I : Γ → Obj height}
  {a b r k x y z i t u v N T Q H : Obj height.{u}} {n m j : Coding.Stage.{u}}

variable {d : Sheet.{u}} {Z' : Γ → Sheet.{u}}

variable {s : Bool} {F : Obj height.{u} → Obj height → Prop}

theorem fires_iff (c : Matches (Lost s) Yes b) (e : side b = boolObj limit s)
    (j : ¬Live b) :
    Fired b ↔ ∃ Q, Claim (Program .test b) (wholeRow b) Q ∧ Success (Lost s) Q := by
  constructor
  · rintro ⟨n,v⟩
    obtain ⟨_,Q,q,z,l,y,p⟩ := (vote_side e).mp v
    have hb : Mem b (sheet n).size := by
      have w := (((tables n).1.2 _).mp y).1
      obtain ⟨_,_,u,h,_⟩ := productObj_iff.mp w
      exact (pair_eq.mp u).1.symm ▸ h
    have a := (mem_words_iff (block_small (size n))).mp q
    refine ⟨Q,⟨z,(size n).of_mem l,(offered_read (tables n).1 (size n) hb q l).mp y⟩,
      ⟨_,size n,a⟩,fun x m => ?_⟩
    obtain ⟨r,t,rfl,u,_⟩ := productObj_iff.mp (a _ m)
    have f := p _ m
    rw [fst_pair,snd_pair] at f
    exact protects c e u v f j
  · rintro ⟨Q,⟨z,l,v⟩,u,g⟩
    obtain ⟨n,m,y,w⟩ := eventual u c.1 l
    by_contra d
    refine d ⟨n,(vote_side e).mpr ⟨e,Q,w,z,y,
      (offered_read (tables n).1 (size n) m w y).mpr v,fun x p => ?_⟩⟩
    obtain ⟨r,t,rfl,a,h⟩ := productObj_iff.mp
      ((mem_words_iff (block_small (size n))).mp w _ p)
    rw [fst_pair,snd_pair]
    exact safe_of_no c e a h (fun f => d ⟨n,f⟩) (g _ p)

theorem matches_test (s : Bool) (v : Native2 Mem F) :
    ∃ b, Matches (Lost s) Yes b ∧ side b = boolObj limit s ∧ ¬ Live b ∧ Program .test b = F := by
  obtain ⟨e,h⟩ := sectionAt_codes limit v
  obtain ⟨k,p⟩ := shown.list.onto e
  have l := shown.list.domain _ _ p
  rw [projectum_eq] at l
  obtain ⟨b,_,c,d,m⟩ := matching (matrix s) yes_strict s _ _ (code_row (bit_row false) l) (bit_row false)
  refine ⟨b,c,d,?_,program_eq (e := e) ?_ h⟩
  · rintro ⟨i,q,u⟩
    exact zero_ne_one limit (code_inj (bit_row false) l (bit_row true) (earlier c.1 q)
      (m.symm.trans u.2.2)).1
  · rw [key,testName_eq l m]
    exact p

theorem translate {R : Obj height.{u} → Obj height → Prop} (u : StrictGraph Mem R) :
    ∃ F, Native2 Mem F ∧ ∀ b, Mem b rows → ∀ Q, R (tagSupport b rows) Q ↔ Claim F (wholeRow b) Q := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  let S := fun P Q => ∃ b, (Mem b rows ∧ P = wholeRow b) ∧ R (tagSupport b rows) Q
  have t : StrictGraph Mem S := by
    have b := (Term.last (v := coords (α := Obj height.{u}) 2)).simple
    have c := @Term.coord (Obj height.{u}) 2
    have q := (b.mem (Term.param rows).simple).conj ((c 0).lift.simple.eq (simple_wholeRow b))
    have k := simple_binary tagCode b (Term.param rows).simple
    exact ((SigmaOne.matrix q).strict.conj (u.on_simple k (c 1).lift.simple)).ex

  obtain ⟨F,v,q⟩ := strict_claim t
  refine ⟨F,v,fun b m Q => ?_⟩
  rw [← q]
  refine ⟨fun a => ⟨b,⟨m,rfl⟩,a⟩,?_⟩
  rintro ⟨a,⟨_,l⟩,p⟩
  have x : Mem (pair b (zeroObj limit)) (wholeRow b) :=
    mem_tagSupport.mpr ⟨_,(cut_point limit _).mpr omegaOne_limit.pos,rfl⟩
  rw [l] at x
  obtain ⟨_,_,eq⟩ := mem_tagSupport.mp x
  exact (pair_eq.mp eq).1.symm ▸ p

theorem incomplete {W : Obj height.{u} → Prop}
    (e : ∀ b, positive W (tagSupport b rows) ↔ ¬Fired b)
    (s : Bool) : ¬Offers (positive W) (Success (Lost s)) := by
  rintro ⟨R,u,v⟩
  obtain ⟨F,n,q⟩ := translate u
  obtain ⟨b,c,p,j,h⟩ := matches_test s n
  have a := fires_iff c p j
  rw [h] at a
  have d := e b
  rw [v, a] at d
  have t : ¬ Fired b ↔ Fired b := by
    rw [a, ← d]
    exact exists_congr fun y => and_congr_left' (q b c.1 y)
  exact iff_not_self t.symm

end OrdinalRecursion.Splitting.Friedman.Balance
