module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ExclusionLabels
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Prediction
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanPropagation

namespace OrdinalRecursion.Splitting.Friedman.Visit

@[expose] public section

open Ordinal Order High Coding

universe u

variable {F : Obj height.{u} → Prop} {R : Obj height.{u} → Obj height → Prop}
  {r k a v t : Obj height.{u}}

def Target (F : Obj height.{u} → Prop) (R : Obj height → Obj height → Prop)
    (i : Bool) (v t : Obj height) := if i then R v t else F (Eval.pair v t)

def Entry (F : Obj height.{u} → Prop) (R : Obj height → Obj height → Prop)
    (i : Bool) (x : Obj height) :=
  ∃ v t, Mem v rows ∧ Mem t time ∧ x = code (boolObj limit i) (code v t) ∧ Target F R i v t

def Matches (F : Obj height.{u} → Prop) (R : Obj height → Obj height → Prop)
    (r : Obj height) :=
  Mem r rows ∧ ∀ i v t, Mem v r → Mem t time → (Predicts r i v t ↔ Target F R i v t)

theorem Matches.correct (p : Matches F R r) : Correct F dependencies r := by
  intro v mv t mt
  rw [dependencies_iff p.1 ((show Cut alpha r from p.1).of_mem mv) mt, p.2 false _ _ mv mt]
  rfl

theorem Matches.exact (p : Matches F R a) :
    Exact (fun z => ¬F z) (block a) (predictionAt a) := by
  intro x
  rw [mem_predictionAt]
  apply and_congr_right
  intro m
  obtain ⟨v,t,rfl,c,b⟩ := productObj_iff.mp m
  rw [fst_pair,snd_pair,p.2 false _ _ c b]
  rfl

theorem Matches.flag (p : Matches F R r) (h : Mem v r) (u : Mem t time) :
    Predicts r true v t ↔ R v t := p.2 true _ _ h u

theorem strict_entry (f : Matrix F) (u : StrictGraph Mem R) (i : Bool) :
    StrictPredicate Mem (Entry F R i) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have a := (Term.last (v := coords (α := Obj height.{u}) 1)).lift
  have b := Term.last (v := Bind (coords (α := Obj height.{u}) 1))
  have t : StrictGraph Mem (Target F R i) := by
    cases i
    · refine SigmaTwo.subst_simple f.entries (f := fun x : Fin 2 → Obj height =>
        ![Eval.pair (x 0) (x 1)]) ?_
      rintro _ ⟨j,rfl⟩
      exact Fin.cases ((Term.coord 0).simple_pair (.coord 1)) (fun j => Fin.elim0 j) j
    · exact u
  have e := (Term.coord (0 : Fin 1)).lift.lift.simple.eq
    (Long.simple_packOrd limit cof_below (Term.param (boolObj limit i)).simple
      (Long.simple_packOrd limit cof_below a.simple b.simple))
  exact ((SigmaOne.matrix (Bounded.mem a (.param rows))).strict.conj
    ((SigmaOne.matrix (Bounded.mem b (.param time))).strict.conj
      ((SigmaOne.matrix e).strict.conj (t.apply a b)))).ex.ex

theorem entry_iff (i : Bool) (b : Mem v rows) (c : Mem t time) :
    (Entry F R false (code (boolObj limit i) (code v t)) ∨
      Entry F R true (code (boolObj limit i) (code v t))) ↔ Target F R i v t := by
  have aux (j) (p : Entry F R j (code (boolObj limit i) (code v t))) : Target F R i v t := by
    obtain ⟨u,w,h,m,e,q⟩ := p
    obtain ⟨x,y⟩ := code_inj (bit_row i) (code_row b (time_row c)) (bit_row j)
      (code_row h (time_row m)) e
    obtain rfl : i = j := by
      cases i <;> cases j
      · rfl
      · exact (zero_ne_one limit x).elim
      · exact (zero_ne_one limit x.symm).elim
      · rfl
    obtain ⟨rfl,rfl⟩ := code_inj b (time_row c) h (time_row m) y
    exact q
  refine ⟨fun p => p.elim (aux false) (aux true), ?_⟩
  intro h
  cases i
  · exact .inl ⟨_,_,b,c,rfl,h⟩
  · exact .inr ⟨_,_,b,c,rfl,h⟩

theorem matching (f : Matrix F) (u : StrictGraph Mem R) (i : Bool)
    (k a : Obj height) (hk : Mem k rows) (ha : Mem a rows) :
    ∃ r, Mem a r ∧ Matches F R r ∧ side r = boolObj limit i ∧ mark r = k := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  let P := fun x => Entry F R false x ∨ Entry F R true x
  have s : StrictPredicate Mem P := (strict_entry f u false).disj (strict_entry f u true)
  have l : LimitOfCardinals height.{u} alpha := by
    intro b c
    obtain ⟨j,hj,t⟩ := cofinal c
    have m := alephL_lt.mpr hj
    exact ⟨_,m,t,(alephL_mem j).2 _ limit (m.trans proper)⟩
  obtain ⟨m,hm,rfl⟩ := (cut_iff limit proper.le _).mp ha
  obtain ⟨δ,hδ,g,_,cl,y,Z,b,e⟩ := predicts.hit_strict (alpha_card _ limit proper)
    omega_lt_alpha theta_eq.ge (.inr l) (Long.Labels.bit_tag limit i)
    (show Cut alpha _ from hk) (max_lt hm one_lt_alpha) s
  let x := point limit y
  have cx : Cut alpha x := (cut_point limit _).mpr hδ
  have eq := label_eq cx b
  refine ⟨x,(point_mem limit _ _).mpr ((le_max_left _ _).trans_lt g),⟨cx,?_⟩,?_,?_⟩
  · intro j v t mv mt
    have gt := (le_max_right _ _).trans_lt g
    have mt' : Cut δ t := Ordinal.toZFSet_subset_toZFSet_iff.mpr gt.le mt
    have p := hδ.le.trans_eq projectum_eq.symm
    have c := Long.packOrd_cut limit cof_below cl p (Long.bit_cut limit
      (omega_lt_one.trans gt).le j) (Long.packOrd_cut limit cof_below cl p mv mt')
    simp only [Predicts,report,eq,Eval.triple,snd_pair]
    rw [e,and_iff_right c]
    exact entry_iff j (cx.of_mem mv) mt
  · simp only [side,eq,Eval.triple,fst_pair]
  · simp only [mark,eq,Eval.triple,fst_pair,snd_pair]

end
end OrdinalRecursion.Splitting.Friedman.Visit
