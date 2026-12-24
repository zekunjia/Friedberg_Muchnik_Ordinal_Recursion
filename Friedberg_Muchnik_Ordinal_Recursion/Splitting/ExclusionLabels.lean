module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RealizationIndex
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.CodeUnique
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Syntax

namespace OrdinalRecursion.Splitting.Friedman.Visit

@[expose] public section

open Ordinal Order High Coding

universe u

variable {r s a i x y z k u v : Obj height.{u}}
  {Γ : Type (u + 1)} {σ : Scope Γ (Obj height.{u})} {R A X I : Γ → Obj height}

noncomputable abbrev code (x y : Obj height.{u}) := Long.packOrd limit cof_below x y

theorem code_row (a : Mem x rows) (b : Mem y rows) : Mem (code x y) rows := by
  have m := Long.packOrd_small limit cof_below (row_cut a) (row_cut b)
  rw [projectum_eq] at m
  exact m

theorem code_inj (a : Mem x rows) (b : Mem y rows) (c : Mem u rows) (d : Mem v rows)
    (e : code x y = code u v) : x = u ∧ y = v :=
  Long.packOrd_inj (h := limit) (l := cof_below) (row_cut a) (row_cut b) (row_cut c) (row_cut d) e

theorem bit_row (i : Bool) : Mem (boolObj limit.{u} i) rows :=
  Long.bit_cut limit omega_lt_alpha.le i

noncomputable def prediction : Obj height.{u} := (Marked.prediction_exists limit cof_below).choose

theorem predicts : Marked.Prediction limit cof_below prediction.{u} :=
  (Marked.prediction_exists limit cof_below).choose_spec

noncomputable def label (r : Obj height.{u}) :=
  lookup limit (Marked.carrier limit cof_below) (RowAt prediction r)

theorem label_eq (c : Mem r rows) (p : RowAt prediction r x) : label r = x :=
  lookup_eq limit ((predicts.row (row_cut c)).mp p).1 p
    (fun _ _ u => (predicts.total (row_cut c)).unique u p)

theorem simple_label (r : Simple σ R) : Simple σ (fun w => label (R w)) :=
  Simple.lookup limit (p := fun w => RowAt prediction (R w)) (Term.param _).simple
    (Short.simple_row (Term.param _).simple r.lift Term.last.simple)

noncomputable def side (r : Obj height.{u}) := fst (label r)
noncomputable def mark (r : Obj height.{u}) := fst (snd (label r))
noncomputable def report (r : Obj height.{u}) := snd (snd (label r))

theorem simple_side (r : Simple σ R) : Simple σ (fun w => side (R w)) := simple_fst (simple_label r)
theorem simple_mark (r : Simple σ R) : Simple σ (fun w => mark (R w)) :=
  simple_fst (simple_snd (simple_label r))

def Test (r : Obj height.{u}) :=
  side r = oneObj limit ∧ ∃ k, Mem k rows ∧ mark r = code (zeroObj limit) k

def Probe (r a : Obj height.{u}) :=
  side r = oneObj limit ∧ Mem a r ∧ mark r = code (oneObj limit) a

noncomputable def testName (r : Obj height.{u}) :=
  lookup limit rows (fun k => mark r = code (zeroObj limit) k)

theorem testName_eq (c : Mem k rows) (e : mark r = code (zeroObj limit) k) : testName r = k :=
  lookup_eq limit c e (fun _ m t => (code_inj (bit_row false) m (bit_row false) c
    (Eq.trans (Eq.symm t) e)).2)

theorem bounded_test (r : Simple σ R) : Bounded Mem σ (fun w => Test (R w)) :=
  ((simple_side r).eq (Term.param _).simple).conj ((Term.param rows).simple.bex
    ((simple_mark r).lift.eq (Long.simple_packOrd limit cof_below
      (Term.param _).simple Term.last.simple)))

theorem simple_testName (r : Simple σ R) : Simple σ (fun w => testName (R w)) :=
  Simple.lookup limit (p := fun w k => mark (R w) = code (zeroObj limit) k)
    (Term.param rows).simple ((simple_mark r).lift.eq
      (Long.simple_packOrd limit cof_below (Term.param _).simple Term.last.simple))

theorem bounded_probe (r : Simple σ R) (a : Simple σ A) :
    Bounded Mem σ (fun w => Probe (R w) (A w)) :=
  ((simple_side r).eq (Term.param _).simple).conj ((a.mem r).conj
    ((simple_mark r).eq (Long.simple_packOrd limit cof_below (Term.param _).simple a)))

theorem Probe.not_test (c : Mem r rows) (p : Probe r a) : ¬ Test r := by
  rintro ⟨_,k,m,u⟩
  exact zero_ne_one limit (code_inj (bit_row false) m (bit_row true)
    ((show Cut alpha r from c).of_mem p.2.1) (u.symm.trans p.2.2)).1

theorem Probe.single (c : Mem r rows) (p : Probe r a) (q : Probe r k) : a = k :=
  (code_inj (bit_row true) ((show Cut alpha r from c).of_mem p.2.1)
    (bit_row true) ((show Cut alpha r from c).of_mem q.2.1) (p.2.2.symm.trans q.2.2)).2

def Predicts (r : Obj height.{u}) (i : Bool) (v t : Obj height) :=
  Mem (code (boolObj limit i) (code v t)) (report r)

theorem bounded_predicts (i : Bool) (r : Simple σ R) (x : Simple σ X) (k : Simple σ I) :
    Bounded Mem σ (fun w => Predicts (R w) i (X w) (I w)) :=
  (Long.simple_packOrd limit cof_below (Term.param _).simple
    (Long.simple_packOrd limit cof_below x k)).mem (simple_snd (simple_snd (simple_label r)))

noncomputable def dependencies : Obj height.{u} :=
  Long.select limit (productObj rows (block rows))
    (fun x => ¬Predicts (fst x) false (fst (snd x)) (snd (snd x)))

theorem dependencies_iff (c : Mem r rows) (m : Mem v rows) (t : Mem i time) :
    RowAt dependencies r (Eval.pair v i) ↔ ¬Predicts r false v i := by
  have a := (@Term.coord (Obj height.{u}) 1 0).simple
  have e : Mem (Eval.pair r (Eval.pair v i)) (productObj rows (block rows)) :=
    productObj_iff.mpr ⟨_,_,rfl,c,productObj_iff.mpr ⟨_,_,rfl,m,t⟩⟩
  rw [RowAt,dependencies,Long.mem_select limit _ (bounded_predicts false (simple_fst a)
    (simple_fst (simple_snd a)) (simple_snd (simple_snd a))).neg,and_iff_right e,
    fst_pair,snd_pair,fst_pair,snd_pair]

noncomputable def predictionAt (a : Obj height.{u}) :=
  Long.select limit (block a) (fun x => ¬Predicts a false (fst x) (snd x))

theorem simple_predictionAt (a : Simple σ A) : Simple σ (fun w => predictionAt (A w)) :=
  Long.simple_select limit (P := fun w x => ¬Predicts (A w) false (fst x) (snd x))
    (Long.simple_product a (Term.param time).simple)
    (bounded_predicts false a.lift (simple_fst Term.last.simple)
      (simple_snd Term.last.simple)).neg

theorem mem_predictionAt : Mem x (predictionAt a) ↔
    Mem x (block a) ∧ ¬Predicts a false (fst x) (snd x) :=
  Long.mem_select limit _ (bounded_predicts false (Term.param a).simple
    (simple_fst (Term.coord 0).simple) (simple_snd (Term.coord 0).simple)).neg

end
end OrdinalRecursion.Splitting.Friedman.Visit
