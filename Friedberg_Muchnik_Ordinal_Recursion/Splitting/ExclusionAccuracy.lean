module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ExclusionProtection

namespace OrdinalRecursion.Splitting.Friedman.Visit

@[expose] public section

open Ordinal Order High Coding

universe u

open Schedule

variable {n m k : Coding.Stage.{u}} {r t a u y H x i z : Obj height.{u}}

open Data Decision

abbrev AccurateLabel (r : Obj height.{u}) := Matches (Forbidden dependencies J) Raised r

theorem eligible_before (m : AccurateLabel r) (s : side r = oneObj limit) (n : Coding.Stage.{u}) :
    (state n).EligibleBefore r := by
  refine ⟨s, ?_⟩
  intro a ma t ct u
  obtain ⟨j,rfl⟩ := of_time ct
  exact (m.flag ma ct).mpr (raised.mpr (flags.mp u).2)

theorem eligible_now (m : AccurateLabel r) (s : side r = oneObj limit) (ma : Mem a (state n).N) :
    (state n).EligibleNow (cut a (state n).orders) r := by
  refine ⟨eligible_before m s n, ?_⟩
  intro b l h
  obtain ⟨e,t⟩ := active_cut.mp h
  exact (m.flag l (stamp_time n)).mpr (raised.mpr
    (mem_raised.mpr ⟨Data.trans (good n).bound ma e,t⟩))

theorem hit_accurate (m : AccurateLabel r) (p : Cause n r t) :
    (Test r ∧ Claim (Program .test r) (wholeRow r) (zeroObj limit)) ∨
      ∃ a, Probe r a ∧ Mem a (state n).raised := by
  rcases p.2.2.2 with u | ⟨a,ma,_,u⟩
  · obtain ⟨_,test,z,c,o⟩ := ((good n).tested p.1).mp u
    exact .inl ⟨test,z,(good n).bound.of_mem c,o⟩
  rcases u with ⟨τ,c,_,q⟩ | ⟨no,h⟩
  · exact .inr ⟨a,((good n).choice ma q p.1 c).2.1,
      mem_raised.mpr ⟨ma,_,(good n).code_span p.1 c,q⟩⟩
  obtain ⟨_,l,_,g⟩ := mem_delta.mp h
  exact (no (mem_raised.mp (raised.mp ((m.flag l (stamp_time n)).mp g))).2).elim

theorem blocked (m : AccurateLabel r) (p : ¬ Clear J (wholeRow r)) :
    (Test r ∧ Claim (Program .test r) (wholeRow r) (zeroObj limit)) ∨
      ∃ a, Probe r a ∧ ∃ n, Mem a (state n).raised := by
  unfold Clear Misses at p
  push Not at p
  obtain ⟨i,B,j,z,e,h⟩ := p
  obtain ⟨t,_,rfl⟩ := mem_tagSupport.mp e
  obtain ⟨n,rfl,rfl⟩ := stages.mp j
  obtain ⟨k,_,c⟩ := source (n:=n) (r:=r) (t:=t) h
  rcases hit_accurate m c with u|⟨a,q,g⟩
  · exact .inl u
  · exact .inr ⟨a,q,k,g⟩

theorem test_rows (T : Obj height.{u} → Obj height → Prop) (t : Native2 Mem T) :
    ∃ r, Cut alpha r ∧ Correct (Forbidden dependencies J) dependencies r ∧
      (¬ Clear J (wholeRow r) ↔ Claim T (wholeRow r) (zeroObj limit)) := by
  obtain ⟨r,m,h,g⟩ := match_test (propagated_matrix dependencies decisions) strict_raised t
  refine ⟨r,m.1,m.correct,?_⟩
  rw [← g]
  constructor
  · intro p
    rcases blocked m p with ⟨_,e⟩|⟨a,q,_⟩
    · exact e
    · exact (q.not_test m.1 h).elim
  rintro ⟨z,cz,o⟩ clear
  obtain ⟨i,l⟩ := below m.1
  obtain ⟨j,b⟩ := below cz
  let n := max i j
  have mr : Mem r (state n).N := bound_mono (le_max_left _ _) _ l
  have mz : Mem z (state n).N := bound_mono (le_max_right _ _) _ b
  have kill := ((good n).tested mr).mpr ⟨eligible_before m h.1 n,h,z,mz,o⟩
  have row := issue (n:=n) (r:=r) (t:=stamp n) ⟨mr,stamp_time n,irreflexive _,.inl kill⟩
  exact clear _ _ (stages.mpr ⟨n,rfl,rfl⟩) _ (mem_tagSupport.mpr ⟨stamp n,stamp_time n,rfl⟩) row

theorem skipped (m : AccurateLabel r) (p : Probe r a) (s : side a = zeroObj limit)
    (no : ¬ ∃ n, Mem a (state n).raised) (h : Mem r (state n).N) :
    Skipped (Program .source a) (fun i => Program (.factor i) a) dependencies a
      (predictionAt a) (state n).result (state n).N (stamp n) r := by
  have ma := Data.trans (good n).bound h p.2.1
  have ready : (state n).Ready a := by
    refine ⟨s,?_⟩
    intro t ct flag
    obtain ⟨k,rfl⟩ := of_time ct
    exact no ⟨k,(flags.mp flag).2⟩
  have na : ¬ (state n).Active (state n).orders a :=
    fun v => no ⟨n,mem_raised.mpr ⟨ma,v⟩⟩
  refine ⟨(state n).before a, (state n).atVisit a, (good n).prefix ma,
    fun _ b _ c g => ban_skipped ma ready na b c g, ?_⟩
  intro τ c g search
  exact na ((good n).acts ma ready h c
    ⟨p,eligible_now m p.1 ma,g,((good n).seek ma h).mpr search⟩)

theorem origins : OriginRule dependencies.{u} J := by
  intro T E t e
  obtain ⟨a,m,s,u,v⟩ := match_origin (propagated_matrix dependencies decisions) strict_raised t e
  refine ⟨a,predictionAt a,m.1,m.exact,?_⟩
  rw [←u,←v]
  by_cases y : ∃ n, Mem a (state n).raised
  · obtain ⟨n,h⟩ := y
    exact .inl (activation h)
  right
  intro M c
  obtain ⟨r,l,d,p⟩ := match_probe (propagated_matrix dependencies decisions) strict_raised m.1 c
  refine ⟨r,l,d.1,d.correct,?_,?_⟩
  · by_contra h
    rcases blocked d h with ⟨u,_⟩ | ⟨b,q,f⟩
    · exact p.not_test d.1 u
    obtain rfl := p.single d.1 q
    exact y f
  intro i hi h B b
  obtain ⟨n,eq,rfl⟩ := stages.mp b
  have eq' : segment hi = (state n).N := by
    change _ = bound (stamp n)
    rw [←eq]
    exact (bound_eq (⟨i,hi.trans_eq kappa_eq.symm⟩ : Coding.Stage.{u})).symm
  rw [eq'] at h ⊢
  rw [eq]
  exact skipped d p s y h

end
end OrdinalRecursion.Splitting.Friedman.Visit
