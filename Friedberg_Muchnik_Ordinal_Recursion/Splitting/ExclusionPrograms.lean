module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ExclusionReports

namespace OrdinalRecursion.Splitting.Friedman.Visit

@[expose] public section

open Ordinal Order High Coding

universe u

variable {a r k U V W z N : Obj height.{u}}
  {Γ : Type (u + 1)} {σ : Scope Γ (Obj height.{u})} {A X Y Z : Γ → Obj height}

inductive Slot
  | test
  | source
  | factor (i : Bool)

noncomputable def descriptor : Slot → Obj height.{u} → Obj height
  | .test, x => x
  | .source, x => fst x
  | .factor false, x => fst (snd x)
  | .factor true, x => snd (snd x)

noncomputable def key : Slot → Obj height.{u} → Obj height
  | .test, r => testName r
  | .source, r => mark r
  | .factor _, r => mark r

noncomputable def target : Slot → Obj height.{u} → Obj height → Obj height
  | .test, _, _ => zeroObj limit
  | .source, x, y => Eval.pair x y
  | .factor _, x, _ => x

noncomputable def names : Obj height.{u} → Obj height → Prop :=
  (presentation limit cof_below.1.le).choose

theorem shown : Presentation names.{u} := (presentation limit cof_below.1.le).choose_spec

def Program (j : Slot) (a x z : Obj height.{u}) :=
  ∃ e, names (key j a) e ∧ sectionAt limit (Eval.pair (descriptor j e) x) z

theorem simple_descriptor (j : Slot) (a : Simple σ A) :
    Simple σ (fun w => descriptor j (A w)) := by
  cases j with
  | test => exact a
  | source => exact simple_fst a
  | factor i =>
    cases i
    · exact simple_fst (simple_snd a)
    · exact simple_snd (simple_snd a)

theorem simple_key (j : Slot) (a : Simple σ A) : Simple σ (fun w => key j (A w)) := by
  cases j with
  | test => exact simple_testName a
  | source => exact simple_mark a
  | factor _ => exact simple_mark a

theorem simple_target (j : Slot) (x : Simple σ X) (y : Simple σ Y) :
    Simple σ (fun w => target j (X w) (Y w)) := by
  cases j with
  | test => exact (Term.param _).simple
  | source => exact Eval.simple_pair x y
  | factor _ => exact x

theorem native_program (j : Slot) (a : Simple σ A) (x : Simple σ X) (z : Simple σ Z) :
    SigmaOne Mem σ (fun w => Program j (A w) (X w) (Z w)) :=
  ((shown.native.on_simple (simple_key j a.lift) Term.last.simple).conj
    ((sectionAt_native limit).on_simple
      (Eval.simple_pair (simple_descriptor j Term.last.simple) x.lift) z.lift)).ex

theorem program_eq {T : Obj height.{u} → Obj height → Prop} {j : Slot} {e : Obj height}
    (n : names (key j a) e)
    (h : ∀ x z, T x z ↔ sectionAt limit (Eval.pair (descriptor j e) x) z) : Program j a = T := by
  funext x z
  apply propext
  rw [h]
  exact ⟨fun ⟨b,g,t⟩ => shown.list.single _ _ _ g n ▸ t,fun t => ⟨e,n,t⟩⟩

theorem match_test {F : Obj height.{u} → Prop} {R T : Obj height → Obj height → Prop}
    (f : Matrix F) (u : StrictGraph Mem R) (p : Native2 Mem T) :
    ∃ r, Matches F R r ∧ Test r ∧ Program .test r = T := by
  obtain ⟨e,h⟩ := sectionAt_codes limit p
  obtain ⟨k,n⟩ := shown.list.onto e
  have c := shown.list.domain _ _ n
  rw [projectum_eq] at c
  obtain ⟨r,_,m,b,v⟩ := matching f u true _ _ (code_row (bit_row false) c) (bit_row false)
  refine ⟨r,m,⟨b,k,c,v⟩,program_eq (e := e) ?_ h⟩
  rw [key,testName_eq c v]
  exact n

theorem match_origin {F : Obj height.{u} → Prop} {R T : Obj height → Obj height → Prop}
    {E : Bool → Obj height → Obj height → Prop}
    (f : Matrix F) (u : StrictGraph Mem R) (p : Native2 Mem T) (q : ∀ i, Native2 Mem (E i)) :
    ∃ a, Matches F R a ∧ side a = zeroObj limit ∧ Program .source a = T ∧
      (fun i => Program (.factor i) a) = E := by
  obtain ⟨e,h⟩ := sectionAt_codes limit p
  choose b g using fun i => sectionAt_codes limit (q i)
  let x := Eval.triple e (b false) (b true)
  obtain ⟨k,n⟩ := shown.list.onto x
  have c := shown.list.domain _ _ n
  rw [projectum_eq] at c
  obtain ⟨a,_,m,l,v⟩ := matching f u false _ _ c (bit_row false)
  have a' : names (mark a) x := v.symm ▸ n
  refine ⟨a,m,l,program_eq (a := a) (j := .source) (e := x) a' ?_,?_⟩
  · simp only [descriptor,x,Eval.triple,fst_pair]
    exact h
  · funext i
    apply program_eq (a := a) (j := .factor i) (e := x) a'
    cases i <;> simp only [descriptor,x,Eval.triple,fst_pair,snd_pair]
    · exact g false
    · exact g true

theorem match_probe {F : Obj height.{u} → Prop} {R : Obj height → Obj height → Prop}
    (f : Matrix F) (u : StrictGraph Mem R) (c : Mem a rows) (b : Mem k rows) :
    ∃ r, Included k r ∧ Matches F R r ∧ Probe r a := by
  obtain ⟨i,hi,rfl⟩ := (cut_iff limit proper.le _).mp c
  obtain ⟨j,hj,rfl⟩ := (cut_iff limit proper.le _).mp b
  have h := max_lt hi hj
  obtain ⟨r,d,m,l,v⟩ := matching f u true _ _ (code_row (bit_row true) c)
    ((cut_point limit (h.trans proper)).mpr h)
  obtain ⟨t,ht,rfl⟩ := (cut_iff limit proper.le _).mp m.1
  have e := (point_mem limit _ _).mp d
  exact ⟨point limit (ht.trans proper),fun _ x => Ordinal.toZFSet_subset_toZFSet_iff.mpr
    ((le_max_right _ _).trans e.le) x,m,l,(point_mem limit _ _).mpr
      ((le_max_left _ _).trans_lt e),v⟩

end
end OrdinalRecursion.Splitting.Friedman.Visit
