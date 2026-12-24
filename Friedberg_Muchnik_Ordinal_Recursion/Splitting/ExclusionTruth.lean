module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ExclusionPrograms

namespace OrdinalRecursion.Splitting.Friedman.Visit

@[expose] public section

open Ordinal Order High Coding

universe u

variable {R : Obj height.{u} → Obj height → Prop} {s : Bool}
  {N T a U V W z : Obj height.{u}} {Γ : Type (u + 1)} {σ : Scope Γ (Obj height.{u})}
  {A X Y Z : Γ → Obj height}

def Trace (R : Obj height.{u} → Obj height → Prop) (s : Bool) (a D T : Obj height) :=
  D.val ∈ S alpha ∧ Exact (fun x => SignedProp s (R a x)) D T

theorem trace_exists (p : Native2 Mem R) (s : Bool) (a D : Obj height)
    (g : D.val ∈ S alpha) : ∃ T, Trace R s a D T := by
  obtain ⟨V,_,q⟩ := words_trace p s
  obtain ⟨⟨T,t,_⟩,e⟩ := q D g a
  exact ⟨T,g,(e _).mp t⟩

theorem trace_strict (p : Native2 Mem R) (s : Bool) (a : Simple σ A)
    (d : Simple σ X) (t : Simple σ Y) :
    SigmaTwo Mem σ (fun w => Trace R s (A w) (X w) (Y w)) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  obtain ⟨V,b,q⟩ := words_trace p s
  have c := @Term.coord (Obj height.{u}) 3
  have v : SigmaTwo Mem σ (fun w => V (A w) (X w) (Y w)) := by
    refine (b (c 0) (c 1) (c 2)).subst_simple (f := fun w => ![A w,X w,Y w]) ?_
    rintro _ ⟨i,rfl⟩
    exact Fin.cases a (fun j => Fin.cases d (fun k => Fin.cases t (fun l => Fin.elim0 l) k) j) i
  have m := d.mem (Term.param (space limit proper)).simple
  exact ((SigmaOne.matrix m).strict.conj v).congr fun w => and_congr_right (fun h =>
    (q _ h _).2 _)

noncomputable def grid (N : Obj height.{u}) :=
  productObj N (productObj (alphabet N) (productObj (alphabet N) (productObj (alphabet N) N)))

theorem grid_small (c : Cut alpha N) : (grid N).val ∈ S alpha := by
  have w := words_small (block_small c)
  obtain ⟨i,t,rfl⟩ := (cut_iff limit proper.le _).mp c
  have b := (toZFSet_mem_S alpha_limit).mpr t
  have p := S_rudClosed alpha.{u}
  exact p.prod b (p.prod w (p.prod w (p.prod w b)))

theorem simple_grid (a : Simple σ A) : Simple σ (fun z => grid (A z)) :=
  Long.simple_product a (Long.simple_product (simple_alphabet a)
    (Long.simple_product (simple_alphabet a) (Long.simple_product (simple_alphabet a) a)))

def Reject (j : Slot) (_a x : Obj height.{u}) :=
  Program j (fst x) (Eval.pair (fst (snd x))
    (target j (fst (snd (snd x))) (fst (snd (snd (snd x)))))) (snd (snd (snd (snd x))))

theorem native_reject (j : Slot) : Native2 Mem (Reject.{u} j) := by
  have x := (@Term.coord (Obj height.{u}) 2 1).simple
  have l := simple_snd (simple_snd x)
  exact native_program j (simple_fst x) (Eval.simple_pair (simple_fst (simple_snd x))
    (simple_target j (simple_fst l) (simple_fst (simple_snd l)))) (simple_snd (simple_snd l))

def Truth (j : Slot) (N T : Obj height.{u}) := Trace (Reject j) false (zeroObj limit) (grid N) T

theorem truth_exists (c : Cut alpha N) (j : Slot) : ∃ T, Truth j N T :=
  trace_exists (native_reject j) _ _ _ (grid_small c)

theorem truth_strict (j : Slot) (a : Simple σ A) (b : Simple σ X) :
    SigmaTwo Mem σ (fun w => Truth j (A w) (X w)) :=
  trace_strict (native_reject j) _ (Term.param _).simple (simple_grid a) b

theorem Truth.read {j : Slot} (p : Truth j N T) (m : Mem a N)
    (u : Mem U (alphabet N)) (v : Mem V (alphabet N)) (w : Mem W (alphabet N)) (t : Mem z N) :
    Mem (Eval.quintuple a U V W z) T ↔ Output (Program j a) U (target j V W) z := by
  have e : Mem (Eval.quintuple a U V W z) (grid N) :=
    productObj_iff.mpr ⟨_,_,rfl,m,productObj_iff.mpr ⟨_,_,rfl,u,productObj_iff.mpr
      ⟨_,_,rfl,v,productObj_iff.mpr ⟨_,_,rfl,w,t⟩⟩⟩⟩
  rw [p.2,and_iff_right e]
  simp only [Reject,Eval.quintuple,fst_pair,snd_pair]
  rfl

theorem alphabet_row (c : Cut alpha N) (r : Mem a N) : Mem (wholeRow a) (alphabet N) := by
  apply (mem_words_iff (block_small c)).mpr
  intro x m
  obtain ⟨t,b,rfl⟩ := mem_tagSupport.mp m
  exact productObj_iff.mpr ⟨_,_,rfl,r,b⟩

theorem simple_wholeRow (a : Simple σ A) : Simple σ (fun z => wholeRow (A z)) :=
  Eval.simple_binary tagCode a (Term.param time).simple

end
end OrdinalRecursion.Splitting.Friedman.Visit
