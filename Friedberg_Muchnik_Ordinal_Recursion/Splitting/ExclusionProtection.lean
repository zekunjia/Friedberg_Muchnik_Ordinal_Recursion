module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ExclusionPrior
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ExclusionRun

namespace OrdinalRecursion.Splitting.Friedman.Visit

@[expose] public section

open Ordinal Order High Coding

universe u

open Schedule

variable {n m k : Coding.Stage.{u}} {r t a u y H x i z : Obj height.{u}}

open Data Decision

variable {b v τ : Obj height.{u}}

theorem cause_eligible (p : Cause n v t) : (state n).EligibleBefore v := by
  rcases p.2.2.2 with u | ⟨b,c,h⟩
  · exact u.1
  · exact (action_eligible (good n) c p.1 h).1

theorem future_delta (l : n < m) (ma : Mem a (state n).N)
    (h : (state n).Active (state n).orders a) (mv : Mem v (state n).N)
    (e : ¬Mem v a) (p : (state m).EligibleBefore v) :
    Mem v ((state n).atVisit a) := by
  have g := good n
  obtain ⟨_,_,q⟩ := h
  have f := ((g.solves.row (g.in_span ma)).mp q).2.2.1.1.1
  have lt : Mem a v := by
    rcases Tame.compare (g.bound.of_mem ma) (g.bound.of_mem mv) with q|u|q
    · exact q
    · exact (zero_ne_one limit (f.symm.trans (u.symm ▸ p.1))).elim
    · exact (e q).elim
  have pred (b) (c : Mem b v) (d : (state n).Active (state n).orders b) :
      Predicts v true b (stamp n) := by
    have mb := Data.trans g.bound mv c
    exact p.2 _ c _ (stamp_time n) (flags.mpr ⟨l,mem_raised.mpr ⟨mb,d⟩⟩)
  refine mem_delta.mpr ⟨mv,lt,⟨⟨p.1,?_⟩,fun b c d => pred b c (active_cut.mp d).2⟩,
    pred _ lt ⟨_,(g.solves.1.row q).2,q⟩⟩
  intro b c i ci r
  obtain ⟨j,rfl⟩ := of_time ci
  obtain ⟨u,y⟩ := flags.mp r
  exact p.2 _ c _ ci (flags.mpr ⟨u.trans l,y⟩)

theorem protection (ma : Mem a (state n).N) (mr : Mem r (state n).N)
    (ct : Mem τ time) (hit : RowAt (state n).orders a (code r τ)) :
    Protection J a ((state n).before a) (state n).N (stamp n) ((state n).atVisit a) r τ := by
  intro i B h v t mv nv no w
  obtain ⟨m,rfl,rfl⟩ := stages.mp h
  obtain ⟨j,_,p⟩ := source w
  have g := good n
  have prior := (before_row (d := state n) (r := v) (t := t) (g.bound.of_mem ma)).mpr
  have act : (state n).Active (state n).orders a := ⟨_,g.code_span mr ct,hit⟩
  rcases lt_trichotomy j n with lt | rfl | lt
  · exact (no (prior ⟨mv,p.2.1,.inl (previous.mpr ⟨_,lt,issue p⟩)⟩)).elim
  · rcases p.2.2.2 with u|⟨b,c,q⟩
    · exact (no (prior ⟨mv,p.2.1,.inr ⟨p.2.2.1,.inl u⟩⟩)).elim
    rcases Tame.compare (g.bound.of_mem c) (g.bound.of_mem ma) with u | rfl | u
    · exact (no (prior ⟨mv,p.2.1,.inr ⟨p.2.2.1,.inr ⟨b,u,q⟩⟩⟩)).elim
    · rcases q.2 with ⟨z,cz,d,y⟩|⟨na,_⟩
      · obtain ⟨rfl,rfl⟩ := code_inj (g.bound.of_mem mv) (time_row cz)
          (g.bound.of_mem mr) (time_row ct) (g.unique ma y hit)
        exact .inl ⟨rfl,d⟩
      · exact (na act).elim
    · exact .inr ⟨delta_after g ma act u c (action_eligible g c mv q) mv nv,p.2.2.1⟩
  · refine .inr ⟨future_delta lt ma act mv nv (cause_eligible p),?_⟩
    obtain ⟨k,rfl⟩ := of_time p.2.1
    exact fun e => p.2.2.1 ((obj_mem limit _ _).mpr (((obj_mem limit _ _).mp e).trans lt))

theorem activation (p : Mem a (state n).raised) :
    Activated (Program .source a) (fun i => Program (.factor i) a)
      dependencies a (predictionAt a) J := by
  have g := good n
  obtain ⟨ma,x,_,h⟩ := mem_raised.mp p
  obtain ⟨ready,r,mr,t,ct,rfl,_,_,ge,s⟩ := ((g.solves.row (g.in_span ma)).mp h).2.2.1
  refine ⟨_,_,_,_,_,_,g.bound,g.bound.of_mem mr,ct,protection ma mr ct h,
    (g.seek ma mr).mp s,_,_,stages.mpr ⟨n,rfl,rfl⟩,?_⟩
  exact issue ⟨mr,ct,ge,.inr ⟨a,ma,ready,.inl ⟨t,ct,irreflexive _,h⟩⟩⟩

end
end OrdinalRecursion.Splitting.Friedman.Visit
