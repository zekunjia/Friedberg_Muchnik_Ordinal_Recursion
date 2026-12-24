module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.BalanceSchedule

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Balance

open Ordinal Order High Coding Visit Eval Schedule

universe u

variable {Γ : Type (u + 1)} {σ : Scope Γ (Obj height.{u})}
  {A X Y Z K I : Γ → Obj height}
  {a b r k x y z i t u v N T Q H : Obj height.{u}} {n m j : Coding.Stage.{u}}

variable {d : Sheet.{u}} {Z' : Γ → Sheet.{u}}

theorem mem_bans {s} : Mem x (d.bans s) ↔
    Mem x (block d.size) ∧ d.banned s (fst x) (snd x) :=
  Long.mem_select limit _ ((SimpleSheet.constant d).banned s (simple_fst (Term.coord 0).simple)
    (simple_snd (Term.coord 0).simple))

theorem row_bans {s} : RowAt (d.bans s) r t ↔
    Mem r d.size ∧ Mem t time ∧ d.banned s r t := by
  rw [RowAt,mem_bans,fst_pair,snd_pair,and_assoc.symm]
  apply and_congr_left'
  constructor
  · intro v
    obtain ⟨_,_,q,l,y⟩ := productObj_iff.mp v
    obtain ⟨rfl,rfl⟩ := pair_eq.mp q
    exact ⟨l,y⟩
  · rintro ⟨l,y⟩
    exact productObj_iff.mpr ⟨_,_,rfl,l,y⟩

theorem previous (s : Bool) :
    Mem x ((sheet n).old s) ↔ ∃ m < n, Mem x ((sheet m).bans s) := by
  obtain ⟨H,h,_⟩ := spec.total _ (obj_cut limit n)
  have v : Visit.Trace (Past s) true H (block (sheet n).size) ((sheet n).old s) := by
    cases s
    · exact (step n h).1
    · exact (step n h).2.1
  refine (v.2 x).trans ((and_iff_right_of_imp fun p => ?_).trans (past_iff h s))
  obtain ⟨m,l,t⟩ := (past_iff h s).mp p
  exact block_incl (bound_mono l.le) _ (mem_bans.mp t).1

def Lost (s : Bool) (x : Obj height.{u}) := ∃ n, Mem x ((sheet n).bans s)

variable {s : Bool}

theorem before {s : Bool} (v : RowAt ((sheet m).bans s) r t) (p : Mem t (stamp n)) :
    RowAt ((sheet n).old s) r t := by
  induction m using WellFoundedLT.induction with
  | ind m ih =>
    rcases (row_bans.mp v).2.2 with q|q
    · obtain ⟨j,l,u⟩ := (previous s).mp q
      exact ih j l u
    · obtain ⟨j,rfl⟩ := of_time (row_bans.mp v).2.1
      have l : ¬ j < m := mt (obj_mem limit _ _).mpr q.2.2.1
      exact (previous s).mpr ⟨m,(le_of_not_gt l).trans_lt ((obj_mem limit _ _).mp p),v⟩

theorem exact_table {N : Obj height.{u}} :
    Exact (Lost s) (productObj N (stamp n))
      (restrictTo (productObj N (stamp n)) ((sheet n).old s)) := by
  intro x
  rw [mem_restrictTo]
  apply and_congr_right
  intro p
  obtain ⟨r,t,rfl,_,g⟩ := productObj_iff.mp p
  constructor
  · intro h
    obtain ⟨m,_,v⟩ := (previous s).mp h
    exact ⟨m,v⟩
  · rintro ⟨m,q⟩
    exact before q g

theorem matrix (s : Bool) : Matrix (Lost.{u} s) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  refine ⟨?_,?_,?_⟩
  · rintro x ⟨n,p⟩
    exact block_incl (D := rows) (U := (sheet n).size) (fun _ c => (size n).of_mem c)
      x (mem_bans.mp p).1
  · intro U b cu cb
    obtain ⟨n,rfl⟩ := of_time cb
    exact ⟨_,cu,cb,exact_table⟩
  · intro Δ w u b X hu hb hX
    have p := Long.simple_product hu.lift.simple hb.lift.simple
    have d := simple_sheet hb.lift.simple Term.last.simple
    have z := hX.lift.simple.eq (simple_restrictTo p (d.old s))
    have q := ((spec.output_strict limit).apply hb.lift .last).conj (SigmaOne.matrix z).strict
    apply ((SigmaOne.matrix (Bounded.cut limit proper.le hu)).strict.conj
      ((SigmaOne.matrix (Bounded.cut limit (one_lt_alpha.trans proper).le hb)).strict.conj q.ex)).congr
    intro c
    constructor
    · rintro ⟨a, f, y, h, e⟩
      obtain ⟨n,l,rfl⟩ := output_iff.mp h
      refine ⟨a,f,?_⟩
      change X c = restrictTo (productObj (u c) (b c)) ((readSheet (b c) (record n)).old s) at e
      rw [e,l]
      exact exact_table
    · rintro ⟨a,f,h⟩
      obtain ⟨n,l⟩ := of_time f
      refine ⟨a,f,record n,output_iff.mpr ⟨n,l,rfl⟩,h.unique ?_⟩
      rw [l]
      exact exact_table

def Yes (b t : Obj height.{u}) := ∃ y, Transfinite.Output Visit.names runs t y ∧
  (readSheet t y).vote b

theorem yes_strict : StrictGraph Mem Yes.{u} := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have t := (@Term.coord (Obj height.{u}) 2 1).lift
  have b := (@Term.coord (Obj height.{u}) 2 0).lift
  exact (((spec.output_strict limit).apply t .last).conj
    (SigmaOne.matrix ((simple_sheet t.simple Term.last.simple).vote b.simple)).strict).ex

theorem yes_iff : Yes b (stamp n) ↔ (sheet n).vote b := by
  constructor
  · rintro ⟨y,p,q⟩
    obtain rfl := (spec.output_total limit _ (obj_cut limit n)).unique p (output_at n)
    exact q
  · exact fun p => ⟨_,output_at n,p⟩

def Fired (b : Obj height.{u}) := ∃ n, (sheet n).vote b

theorem fired_strict : StrictPredicate Mem Fired.{u} := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  apply (yes_strict.apply (Term.coord 0).lift .last).ex.congr
  intro w
  constructor
  · rintro ⟨t,y,u,v⟩
    obtain ⟨n,rfl,rfl⟩ := output_iff.mp u
    exact ⟨n,v⟩
  · rintro ⟨n,p⟩
    exact ⟨_,yes_iff.mpr p⟩

end OrdinalRecursion.Splitting.Friedman.Balance
