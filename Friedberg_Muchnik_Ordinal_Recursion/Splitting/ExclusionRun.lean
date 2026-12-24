module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ExclusionInstruction

namespace OrdinalRecursion.Splitting.Friedman.Visit

@[expose] public section

open Ordinal Order High Coding

universe u

open Schedule

variable {n m k : Coding.Stage.{u}} {r t a u y H x i z : Obj height.{u}}

theorem value_eq (h : histories (stamp n) H) (e : RowAt H (stamp m) i) (g : names i x) :
    fst x = output m :=
  (run.output_total limit _ (obj_cut limit m)).unique
    ⟨i,x,⟨_,_,h,e⟩,g,rfl⟩ (output_at m)

theorem earlier_record (h : histories (stamp n) H) (l : m < n) :
    ∃ i x, RowAt H (stamp m) i ∧ names i x ∧ fst x = output m := by
  have e := (obj_mem limit _ _).mpr l
  obtain ⟨i,p⟩ := run.rows _ _ _ h e
  obtain ⟨x,q,_⟩ := run.read _ _ _ _ h e p
  exact ⟨i,x,p,q,value_eq h p q⟩

theorem old_iff (h : histories (stamp n) H) :
    Old H z ↔ ∃ m < n, Mem z (state m).result := by
  constructor
  · rintro ⟨a,i,x,u,v,e⟩
    obtain ⟨m,l,rfl⟩ := (within limit).mp ((run.shape _ _ h).domain u)
    rw [value_eq h u v] at e
    exact ⟨m,l,e⟩
  · rintro ⟨m,l,t⟩
    obtain ⟨i,x,p,q,e⟩ := earlier_record h l
    exact ⟨_,i,x,p,q,by rw [e]; exact t⟩

theorem flag_iff (h : histories (stamp n) H) :
    Flag H (Eval.pair a (stamp m)) ↔ m < n ∧ Mem a (state m).raised := by
  rw [Flag,fst_pair,snd_pair]
  constructor
  · rintro ⟨i,x,u,v,e⟩
    rw [value_eq h u v] at e
    exact ⟨(obj_mem limit _ _).mp ((run.shape _ _ h).domain u),e⟩
  · rintro ⟨l,t⟩
    obtain ⟨i,x,p,q,e⟩ := earlier_record h l
    exact ⟨i,x,p,q,by rw [e]; exact t⟩

theorem previous : Mem z (state n).past ↔ ∃ m < n, Mem z (state m).result := by
  obtain ⟨H,h,_⟩ := run.total _ (obj_cut limit n)
  have e := (instruction n h).2.1.2 z
  refine e.trans ((and_iff_right_of_imp fun p => ?_).trans (old_iff h))
  obtain ⟨m,l,t⟩ := (old_iff h).mp p
  exact block_incl (bound_mono l.le) _ (Data.mem_bans.mp t).1

theorem flags : RowAt (state n).flags a (stamp m) ↔ m < n ∧ Mem a (state m).raised := by
  obtain ⟨H,h,_⟩ := run.total _ (obj_cut limit n)
  have e := (instruction n h).1.2 (Eval.pair a (stamp m))
  refine e.trans ((and_iff_right_of_imp fun p => ?_).trans (flag_iff h))
  obtain ⟨l,t⟩ := (flag_iff h).mp p
  exact productObj_iff.mpr ⟨_,_,rfl,bound_mono l.le _ (Data.mem_raised.mp t).1,stamp_time m⟩

def J (i B : Obj height.{u}) :=
  ∃ y, Transfinite.Output names histories i y ∧ B = (decode i y).result

def Raised (a i : Obj height.{u}) :=
  ∃ y, Transfinite.Output names histories i y ∧ Mem a (decode i y).raised

theorem strict_J : StrictGraph Mem J.{u} := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have i := (@Term.coord (Obj height.{u}) 2 0).lift
  exact (((run.output_strict limit).apply i .last).conj (SigmaOne.matrix
    ((Term.coord 1).lift.simple.eq (simple_decode i.simple Term.last.simple).result)).strict).ex

theorem strict_raised : StrictGraph Mem Raised.{u} := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have i := (@Term.coord (Obj height.{u}) 2 1).lift
  exact (((run.output_strict limit).apply i .last).conj (SigmaOne.matrix
    ((Term.coord 0).lift.simple.mem (simple_decode i.simple Term.last.simple).raised)).strict).ex

theorem output_iff : Transfinite.Output names histories i y ↔ ∃ n, i = stamp n ∧ y = output n := by
  constructor
  · intro p
    have u := p
    obtain ⟨_,_,⟨_,_,h,t⟩,_⟩ := u
    obtain ⟨n,rfl⟩ := of_cut limit ((run.domain _ _ h).of_mem ((run.shape _ _ h).domain t))
    exact ⟨n,rfl,(run.output_total limit _ (obj_cut limit n)).unique p (output_at n)⟩
  · rintro ⟨n,rfl,rfl⟩
    exact output_at n

theorem stages : J i y ↔ ∃ n, i = stamp n ∧ y = (state n).result := by
  constructor
  · rintro ⟨b,p,rfl⟩
    obtain ⟨n,rfl,rfl⟩ := output_iff.mp p
    exact ⟨n,rfl,rfl⟩
  · rintro ⟨n,rfl,rfl⟩
    exact ⟨_,output_at n,rfl⟩

theorem raised : Raised a (stamp n) ↔ Mem a (state n).raised := by
  constructor
  · rintro ⟨b,p,t⟩
    obtain ⟨m,e,rfl⟩ := output_iff.mp p
    obtain rfl := (obj_eq limit _ _).mp e
    exact t
  · exact fun h => ⟨_,output_at n,h⟩

def Cause (n : Coding.Stage.{u}) (r t : Obj height) :=
  Mem r (state n).N ∧ Mem t time ∧ ¬Mem t (stamp n) ∧
    ((state n).Tested r ∨ ∃ b, Mem b (state n).N ∧ (state n).Action b (state n).orders r t)

theorem issue (c : Cause n r t) : RowAt (state n).result r t :=
  Data.row_bans.mpr ⟨c.1,c.2.1,.inr c.2.2⟩

theorem later (e : RowAt (state m).result r t) (l : m ≤ n) : RowAt (state n).result r t := by
  rcases l.eq_or_lt with rfl|lt
  · exact e
  obtain ⟨a,b,_⟩ := Data.row_bans.mp e
  exact Data.row_bans.mpr ⟨bound_mono lt.le _ a,b,.inl (previous.mpr ⟨m,lt,e⟩)⟩

theorem source (e : RowAt (state n).result r t) : ∃ m ≤ n, Cause m r t := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    obtain ⟨a,b,u|v⟩ := Data.row_bans.mp e
    · obtain ⟨m,l,w⟩ := previous.mp u
      obtain ⟨k,bk,c⟩ := ih m l w
      exact ⟨k,bk.trans l.le,c⟩
    · exact ⟨n,le_rfl,a,b,v⟩

theorem decisions : DecisionStages J.{u} := by
  refine ⟨strict_J,?_,?_,?_⟩
  · intro i c
    obtain ⟨n,rfl⟩ := of_time c
    refine ⟨_,⟨_,output_at n,rfl⟩,fun B p => ?_⟩
    obtain ⟨m,e,rfl⟩ := stages.mp p
    obtain rfl := (obj_eq limit _ _).mp e
    rfl
  · intro i B p
    obtain ⟨n,rfl,rfl⟩ := stages.mp p
    exact fun _ u => block_incl (D := rows) (U := (state n).N) (fun _ m => (good n).bound.of_mem m) _ (Data.mem_bans.mp u).1
  · intro i B p j A q r t h m
    obtain ⟨n,rfl,rfl⟩ := stages.mp p
    obtain ⟨l,rfl,rfl⟩ := stages.mp q
    obtain ⟨k,_,c⟩ := source m
    obtain ⟨w,rfl⟩ := of_time c.2.1
    exact later (issue c) ((le_of_not_gt (mt (obj_mem limit _ _).mpr c.2.2.1)).trans
      ((obj_mem limit _ _).mp h).le)

end
end OrdinalRecursion.Splitting.Friedman.Visit
