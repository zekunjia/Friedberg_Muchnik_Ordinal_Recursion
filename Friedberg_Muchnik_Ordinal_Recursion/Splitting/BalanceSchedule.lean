module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.BalanceVotes
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Transfinite

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Balance

open Ordinal Order High Coding Visit Eval Schedule

universe u

variable {Γ : Type (u + 1)} {σ : Scope Γ (Obj height.{u})}
  {A X Y Z K I : Γ → Obj height}
  {a b r k x y z i t u v N T Q H : Obj height.{u}} {n m j : Coding.Stage.{u}}

noncomputable def readSheet (i x : Obj height.{u}) : Sheet.{u} :=
  ⟨i, Coding.bound i, fun s => if s then fst (snd x) else fst x,
    fst (snd (snd x)), snd (snd (snd x))⟩

theorem simple_sheet (a : Simple σ A) (x : Simple σ X) :
    SimpleSheet σ (fun w => readSheet (A w) (X w)) := by
  have c := simple_snd (simple_snd x)
  refine ⟨a, simple_bound a, ?_, simple_fst c, simple_snd c⟩
  intro i
  cases i
  · exact simple_fst x
  · exact simple_fst (simple_snd x)

def Past (s : Bool) (H x : Obj height.{u}) :=
  ∃ i k w, RowAt H i k ∧ Visit.names k w ∧ Mem x ((readSheet i (fst w)).bans s)

theorem past_native (s : Bool) : Native2 Mem (Past.{u} s) := by
  let l := coords (α := Obj height.{u}) 2
  have c := @Term.coord (Obj height.{u}) 2
  have i := (Term.last (v := l)).lift.lift
  have k := (Term.last (v := Bind l)).lift
  have d := simple_sheet i.simple (simple_fst Term.last.simple)
  exact ((SigmaOne.matrix (Bounded.rowAt (c 0).lift.lift.lift i k)).conj
    ((shown.native.apply k .last).conj
      (.matrix ((c 1).lift.lift.lift.simple.mem (d.bans s))))).ex.ex.ex

def Step (i H x : Obj height.{u}) :=
  let d := readSheet i x
  Visit.Trace (Past false) true H (block d.size) (d.old false) ∧
    Visit.Trace (Past true) true H (block d.size) (d.old true) ∧
    Offered d.size d.offers ∧ Rejected d.size d.errors

theorem step_strict : Strict3 Mem Step.{u} := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have c := @Term.coord (Obj height.{u}) 3
  have d := simple_sheet (c 0).simple (c 2).simple
  have b := Long.simple_product d.size (Term.param time).simple
  have p (s) := Visit.trace_strict (past_native s) true (c 1).simple b (d.old s)
  have l := (Term.param (zeroObj limit.{u})).simple (v := coords 3)
  exact (p false).conj ((p true).conj
    ((Visit.trace_strict denied_native false l (simple_grid d.size) d.offers).conj
      (Visit.trace_strict bad_native false l (Long.simple_product d.size d.size) d.errors)))

theorem step_total (i H : Obj height.{u}) (c : Cut (kappa height) i) :
    ∃ y, Step i H y := by
  obtain ⟨n,rfl⟩ := Schedule.of_cut limit c
  have b : Cut alpha (Coding.bound (stamp n)) := bound_row n
  choose p h using fun s => Visit.trace_exists (past_native s) true H _ (block_small b)
  obtain ⟨U,u⟩ := Visit.trace_exists denied_native false (zeroObj limit) _ (grid_small b)
  obtain ⟨V,v⟩ := Visit.trace_exists bad_native false (zeroObj limit) _ (square_small b)
  exact ⟨quadruple (p false) (p true) U V, by
    simp only [Step,readSheet,quadruple,fst_pair,snd_pair,ite_true,Bool.false_eq_true,ite_false]
    exact ⟨h _,h _,u,v⟩⟩

theorem schedule : ∃ R, Transfinite.Certificates Step.{u} R Visit.names :=
  Transfinite.certified_named limit shown step_strict step_total

noncomputable def runs := schedule.{u}.choose
theorem spec : Transfinite.Certificates Step.{u} runs Visit.names := schedule.choose_spec

noncomputable def record (n : Coding.Stage.{u}) :=
  (spec.output_total limit _ (obj_cut limit n)).choose

noncomputable def sheet (n : Coding.Stage.{u}) := readSheet (stamp n) (record n)

theorem output_at (n : Coding.Stage.{u}) : Transfinite.Output Visit.names runs (stamp n) (record n) :=
  (spec.output_total limit _ (obj_cut limit n)).choose_spec.1

theorem output_iff : Transfinite.Output Visit.names runs i y ↔ ∃ n, i = stamp n ∧ y = record n := by
  constructor
  · intro p
    have u := p
    obtain ⟨_,_,⟨_,_,h,t⟩,_⟩ := u
    obtain ⟨n,rfl⟩ := of_cut limit ((spec.domain _ _ h).of_mem ((spec.shape _ _ h).domain t))
    exact ⟨n,rfl,(spec.output_total limit _ (obj_cut limit n)).unique p (output_at n)⟩
  · rintro ⟨n,rfl,rfl⟩
    exact output_at n

theorem step (n : Coding.Stage.{u}) (p : runs (stamp n) H) : Step (stamp n) H (record n) := by
  obtain ⟨_,_,⟨_,_,g,e⟩,x,rfl'⟩ := output_at n
  have h := spec.decoded g ((spec.shape _ _ g).domain e) e x
  rwa [spec.coherent g p ((spec.shape _ _ g).domain e), rfl'] at h

theorem past_iff (h : runs (stamp n) H) (s : Bool) :
    Past s H x ↔ ∃ m < n, Mem x ((sheet m).bans s) := by
  have eq {j : Coding.Stage.{u}} {w k} (p : RowAt H (stamp j) k) (v : Visit.names k w) :
      fst w = record j :=
    (spec.output_total limit _ (obj_cut limit j)).unique
      ⟨k,w,⟨_,_,h,p⟩,v,rfl⟩ (output_at j)
  constructor
  · rintro ⟨i,k,w,e,g,t⟩
    obtain ⟨m,rfl⟩ := of_cut limit ((obj_cut limit n).of_mem ((spec.shape _ _ h).domain e))
    rw [eq e g] at t
    exact ⟨m,(obj_mem limit _ _).mp ((spec.shape _ _ h).domain e),t⟩
  · rintro ⟨m,p,y⟩
    have u := (obj_mem limit _ _).mpr p
    obtain ⟨k,e⟩ := spec.rows _ _ _ h u
    obtain ⟨w,v,_⟩ := spec.read _ _ _ _ h u e
    exact ⟨_,k,w,e,v,by rw [eq e v]; exact y⟩

theorem size (n : Coding.Stage.{u}) : Cut alpha (sheet n).size := bound_row n
theorem date (n : Coding.Stage.{u}) : Mem (sheet n).date time := stamp_time n

theorem tables (n : Coding.Stage.{u}) :
    Offered (sheet n).size (sheet n).offers ∧ Rejected (sheet n).size (sheet n).errors :=
  (step n (spec.total _ (obj_cut limit n)).exists.choose_spec).2.2

end OrdinalRecursion.Splitting.Friedman.Balance
