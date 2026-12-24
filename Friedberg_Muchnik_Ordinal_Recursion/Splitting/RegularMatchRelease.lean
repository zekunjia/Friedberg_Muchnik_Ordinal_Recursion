module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularMatchHits
import Mathlib.Order.OrderIsoNat

namespace OrdinalRecursion.Splitting.RegularMatch

@[expose] public section

open Ordinal Order High Addresses Single

universe u
variable {β κ : Ordinal.{u}}

open Matched NativeRun Tame Eval

variable {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β} {hk : κ ≤ projectum β}
  {E U : Obj β → Obj β → Prop}

namespace Engine

variable (D : Engine h l hk E U) {z t s H R V L A P q Q r y x M N W b i : Obj β}

noncomputable def clock (h : IsSuccLimit β) (i : CofinalityIndex β) : Obj β :=
  point h (i.property.trans_le (sigmaOneCof_le h))

theorem clock_lt (h : IsSuccLimit β) {a b : CofinalityIndex β} :
    Mem (clock h a) (clock h b) ↔ a < b :=
  point_mem h _ _

theorem to_clock (h : IsSuccLimit β) (ht : Cut (sigmaOneCof β) t) :
    ∃ a : CofinalityIndex β, clock h a = t := by
  obtain ⟨i, hi, rfl⟩ := (cut_iff h (sigmaOneCof_le h) _).mp ht
  exact ⟨⟨i, hi⟩, rfl⟩

theorem clock_cut (h : IsSuccLimit β) (i : CofinalityIndex β) : Cut (sigmaOneCof β) (clock h i) :=
  (cut_point h _).mpr i.property

def times (z y : Obj β) : Set (CofinalityIndex β) := {i | ∃ q, D.Hit z (clock h i) q y}

theorem times_finite (z y : Obj β) : (D.times z y).Finite := by
  let S := ↥(D.times z y)
  let rank := fun i : S => i.property.choose
  have atRank (i : S) : D.Hit z (clock h i.val) (rank i) y := i.property.choose_spec
  have : WellFoundedGT S := by
    refine (InvImage.wf (fun i : S => (rank i).val) ZFSet.mem_wf).mono ?_
    intro i j lt
    exact D.decreases (atRank i) (atRank j) ((clock_lt h).mpr lt)
  exact Finite.of_wellFoundedLT_of_wellFoundedGT S

def Released (z q : Obj β) := ∃ Q, E q Q ∧ U (snd z) (pair (fst z) Q)

theorem survives (m : D.Hit z t q y) (f : ¬ Released (E:=E) (U:=U) z q)
    (v : Value D.Next z s V) : Mem y (fst V) := by
  obtain ⟨W,w,b⟩ := m
  have hit : D.Hit z t q y := ⟨_,w,b⟩
  have a := (D.edge w hit).1
  induction s using WellFounded.induction
      (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf) generalizing V with
  | h s ih =>
    rcases Tame.compare (D.time w) (D.time v) with lt|rfl|lt
    · obtain ⟨H,_,R,_,g,_,r,eq,_⟩ := D.unpack v
      rw [eq,mem_liveSet]
      refine ⟨D.domain w a,?_,.inr ⟨_,D.in_history g lt w,q,?_,?_,?_⟩⟩
      · intro u e
        obtain ⟨i,mi,Y,p,rfl⟩ := ((g.exact D.single) _).mp e
        rw [snd_pair]
        exact ih i mi p
      · obtain ⟨_,k⟩ := D.hit_first hit
        exact D.names.list.domain _ _ (D.first_info k).2
      · rw [snd_pair]; exact b
      · exact fun e => f ((D.notices.exact_union _ _).mpr ⟨_,_,r,e⟩)
    · rwa [v.unique D.single w]
    · exact D.earlier lt w v a

def AlwaysReleased (z y : Obj β) :=
  ∀ t q, D.Hit z t q y → Released (E:=E) (U:=U) z q

theorem cleared_after (all : D.AlwaysReleased z y) (i : D.times z y) :
    ∃ k : CofinalityIndex β, ∀ j : CofinalityIndex β, k < j → ∀ R, D.releases z (clock h j) R →
      ∀ q, D.Hit z (clock h i.val) q y → Mem q R := by
  obtain ⟨q,p⟩ := i.property
  obtain ⟨s,S,v,m⟩ := (D.notices.exact_union _ _).mp (all _ _ p)
  obtain ⟨s',rfl⟩ := to_clock h (D.notices.domain _ _ _ v)
  refine ⟨s',?_⟩
  intro j lt R e r w
  obtain rfl := D.same_time p w
  exact D.notices.increasing _ _ _ _ _ v e ((clock_lt h).mpr lt) m

theorem removed (all : D.AlwaysReleased z y) (d : Domain h κ y) :
    ∃ s V, Value D.Next z s V ∧ ¬Mem y (fst V) := by
  obtain ⟨b, hb, p⟩ := d
  obtain ⟨i, rfl⟩ := to_clock h hb
  have : Finite ↥(D.times z y) := D.times_finite z y
  have : Nonempty (CofinalityIndex β) := ⟨i⟩
  let k := fun n : D.times z y => (D.cleared_after all n).choose
  obtain ⟨a, hk⟩ := (Set.finite_range k).bddAbove
  let j : CofinalityIndex β :=
    ⟨succ (max i a).val, (sigmaOneCof_limit h).succ_lt (max i a).property⟩
  have lt : max i a < j := lt_succ (max i a).val
  obtain ⟨V, v, _⟩ := D.values z (clock h j) (clock_cut h j)
  refine ⟨_, _, v, ?_⟩

  obtain ⟨H,_,R,_,g,_,r,eq,_⟩ := D.unpack v
  rw [eq,mem_liveSet]
  rintro ⟨_,_,high|⟨w,m,q,_,e,b⟩⟩
  · exact high _ ((clock_lt h).mpr ((le_max_left _ _).trans_lt lt)) p
  obtain ⟨s,_,W,u,rfl⟩ := ((g.exact D.single) _).mp m
  rw [snd_pair] at e
  obtain ⟨s',rfl⟩ := to_clock h (D.time u)
  let n : D.times z y := ⟨s',q,_,u,e⟩
  have bd : k n ≤ a := hk (Set.mem_range_self n)
  exact b ((D.cleared_after all n).choose_spec j
    ((bd.trans (le_max_right _ _)).trans_lt lt) R r q ⟨_,u,e⟩)

def Oracle (z i y : Obj β) :=
  Cut (projectum β) y ∧ y ≠ oneObj h ∧
    ∃ s V, Value D.Next (pair i z) s V ∧ ¬Mem y (fst V)

theorem oracle_native (z i : Obj β) : Native1 Mem (D.Oracle z i) := by
  have y := @Term.coord (Obj β) 1 0
  have s := (Term.last (v := coords (α := Obj β) 1)).lift
  have e := (Bounded.cut h (projectum_le h) y)
  exact (SigmaOne.matrix e).conj ((SigmaOne.matrix (Bounded.eq y (.param (oneObj h))).neg).conj (((D.value_native.apply (.param (pair i z)) s .last).conj
    (.matrix ((simple_fst Term.last.simple).mem_term y.lift.lift).neg)).ex.ex))

theorem oracle_iff (z i : Obj β) (cy : Cut (projectum β) y) :
    ¬ D.Oracle z i y ↔ y = oneObj h ∨
      ∃ q Q t, D.Hit (pair i z) t q y ∧ E q Q ∧ ¬ U z (pair i Q) := by
  constructor
  · intro no
    by_cases o : y = oneObj h
    · exact .inl o
    right
    have v (t V) (u : Value D.Next (pair i z) t V) : Mem y (fst V) :=
      Classical.byContradiction fun p => no ⟨cy,o,_,_,u,p⟩
    obtain ⟨V,u,_⟩ := D.values (pair i z) (zeroObj h)
      ((cut_point h _).mpr (sigmaOneCof_limit h).pos)
    by_contra b
    have all : D.AlwaysReleased (pair i z) y := by
      intro t q m
      obtain ⟨Q,p⟩ := D.hit_first m
      have eq := (D.first_info p).2
      refine ⟨Q,eq,?_⟩
      rw [snd_pair,fst_pair]
      exact Classical.byContradiction fun r => b ⟨q,Q,t,m,eq,r⟩
    exact no ⟨cy,o,D.removed all (D.domain u (v _ _ u))⟩
  · rintro (e|⟨q,Q,t,m,p,w⟩) ⟨_,o,s,V,v,no⟩
    · exact o e
    apply no
    refine D.survives m ?_ v
    rintro ⟨Q',p',u⟩
    rw [snd_pair,fst_pair,D.names.list.single _ _ _ p' p] at u
    exact w u

end Engine

end

end OrdinalRecursion.Splitting.RegularMatch
