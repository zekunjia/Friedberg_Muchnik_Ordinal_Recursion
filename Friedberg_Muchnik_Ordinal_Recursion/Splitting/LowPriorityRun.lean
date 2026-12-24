module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityOutputs

@[expose] public section

namespace OrdinalRecursion.Splitting.LowPriority.Setup

open Ordinal Order High Decision Single Addresses Eval Schedule Approximation Splitting.Priority

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  (d : Setup h l) {z : Obj β}

theorem pass_exists (a : StrictCofinalityIndex β) (old : ∀ i, Mem i (obj h a) → ∃ X, d.record i X) :
    ∃ G, d.pass (obj h a) G := by
  have q := d.solution.rule
  let P := NameRule.At (RecordRule.ByName d.E d.M) (source h l)
  have tot : TotalOn a.val P := by
    intro x m
    obtain ⟨_,y,u,_⟩ := old x m
    exact ⟨y,u,fun _ v => q.at_single h v u⟩
  have cod : ∀ i k, P i k → Cut (projectum β) k := by
    rintro i k ⟨_,F,_,t⟩
    exact q.below i F k t
  obtain ⟨G,g,_⟩ := Transfinite.short_exact h a.property (q.at_strict h (source h l))
    tot (D := obj h a) rfl (.inr (fun _ _ _ t => cod _ _ t))
  refine ⟨G,⟨?_,?_⟩,?_⟩
  · intro x m
    obtain ⟨i,c,y,v,rfl⟩ := (g x).mp m
    exact ⟨i,c,y,cod i y v,rfl⟩
  · intro i m
    obtain ⟨y,u,_⟩ := tot i m
    exact ⟨y,cod _ _ u,(Scale.exact_row g).mpr ⟨m,u⟩⟩
  · intro i k r
    obtain ⟨t,_,F,ok,step⟩ := (Scale.exact_row g).mp r
    obtain ⟨j,rfl⟩ := of_cut h ((obj_cut h a).of_mem t)
    have eq : cut (obj h j) G = F := by
      refine Eq.trans (Decision.cut_eq ?_) ok.1.1.cut_eq
      intro z hz y
      rw [Scale.exact_row g, ok.exact h q j.property.le (j.property.trans_le (cap h))]
      exact (and_iff_right (((ZFSet.isOrdinal_toZFSet _).mem (obj_cut h a)).isTransitive.mem_trans hz t)).trans
        (and_iff_right (show Cut j.val z from hz)).symm
    rw [eq]
    exact step

theorem view {G : Obj β} (a : StrictCofinalityIndex β) (pass : d.pass (obj h a) G) :
    ∃ H, View h l d.E (Project h) (obj h a) G H := by
  refine view_exists h l d.names (projection h l) pass.1 (fun i x y p q =>
    d.single ((d.prior_of_pass pass).mp p).2 ((d.prior_of_pass pass).mp q).2)
    (fun i x p => d.projection_exists ((d.prior_of_pass pass).mp p).2)

theorem old {G H : Obj β} (a : StrictCofinalityIndex β) (pass : d.pass (obj h a) G)
    (v : View h l d.E (Project h) (obj h a) G H) :
    ∀ z, Mem z H → d.Recorded (fst z) (data z) := by
  intro z m
  obtain ⟨i,t,u,_,rfl⟩ := v.2.1.1 _ m
  obtain ⟨x,g⟩ := v.prior h l d.names t
  obtain ⟨_,_,_,_,_,_,_,_,s,rfl,_⟩ := d.has_step ((d.prior_of_pass pass).mp g).2
  obtain ⟨_,_,rfl⟩ := (project_iff h).mp (v.value h l g (show RowAt _ _ u from m))
  rw [data,snd_pair,fst_pair,fst_pair]
  exact d.saved s

theorem at_all (a : StrictCofinalityIndex β) : ∃ X, d.record (obj h a) X := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have m : ∀ i, Mem i (obj h a) → ∃ X, d.record i X := by
      intro i t
      obtain ⟨j,rfl⟩ := of_cut h ((obj_cut h a).of_mem t)
      exact ih j ((obj_mem h _ _).mp t)
    obtain ⟨G,g⟩ := d.pass_exists a m
    obtain ⟨H,v⟩ := d.view a g
    have past := earlier_exists h l d.names (obj_cut h a) v
    obtain ⟨u,w⟩ := step_exists h l d.D d.B d.L d.names d.list
      (d.names.list.domain _ _ d.empty) past d.z G
    obtain ⟨C,p⟩ := d.succeeds (obj h a) G ⟨u,obj_cut h a,H,v,w⟩
    obtain ⟨_,F,f,e⟩ := d.agrees _ _ _ p
    obtain rfl := v.unique h l d.names (projection h l) f
    obtain ⟨X,t⟩ := d.solution.step _ _ _ p (d.permits e past (d.old a g v))
    obtain ⟨k,c⟩ := d.names.list.onto X
    exact ⟨X,k,⟨obj_cut h a,G,g,X,c,t⟩,c⟩

structure Stage (d : Setup h l) (a : StrictCofinalityIndex β) where
  G : Obj β
  H : Obj β
  C : Obj β
  s : Obj β
  Y : Obj β
  w : Obj β
  r : Obj β
  pass : d.pass (obj h a) G
  view : View h l d.E (Project h) (obj h a) G H
  step : d.step (obj h a) G H C
  record : d.record (obj h a) (pairTriple C s Y w)
  installed : d.M (obj h a) G (pairTriple C s Y w)
  onRow : OnRow h Y r
  blank : ∀ u, C = Single.blank h u → Y = zeroObj h

theorem stage_exists (a : StrictCofinalityIndex β) : Nonempty (Stage d a) := by
  obtain ⟨X,q⟩ := d.at_all a
  obtain ⟨G,H,C,s,Y,w,g,v,t,rfl,m,b⟩ := d.has_step q
  obtain ⟨_,_,p⟩ := d.projection_exists q
  obtain ⟨r,u,_⟩ := (project_iff h).mp p
  exact ⟨G,H,C,s,Y,w,r,g,v,t,q,m,u,b⟩

noncomputable def atStage (a : StrictCofinalityIndex β) : Stage d a := Classical.choice (d.stage_exists a)
noncomputable abbrev H (a : StrictCofinalityIndex β) := (d.atStage a).H
noncomputable abbrev G (a : StrictCofinalityIndex β) := (d.atStage a).G
noncomputable abbrev C (a : StrictCofinalityIndex β) := (d.atStage a).C
noncomputable def row (a : StrictCofinalityIndex β) :=
  pair (obj h a) (pair (fst (d.C a)) (d.atStage a).r)

theorem past (a : StrictCofinalityIndex β) : Past (obj h a) (d.H a) :=
  earlier_exists h l d.names (obj_cut h a) (d.atStage a).view

theorem at_step (a : StrictCofinalityIndex β) : d.step (obj h a) (d.G a) (d.H a) (d.C a) :=
  (d.atStage a).step

@[simp] theorem time (a : StrictCofinalityIndex β) : fst (d.row a) = obj h a := fst_pair _ _
@[simp] theorem data_eq (a : StrictCofinalityIndex β) : data (d.row a) = fst (d.C a) := by
  rw [data,row,snd_pair,fst_pair]
@[simp] theorem index_eq (a : StrictCofinalityIndex β) : index (d.row a) = (d.atStage a).r := by
  rw [index,row,snd_pair,snd_pair]

def R (n H : Obj β) := Cut (kappa β) n ∧ ∃ G, d.pass n G ∧ View h l d.E (Project h) n G H

theorem strict : StrictGraph Mem d.R := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have n := @Term.coord (Obj β) 2 0
  have t := @Term.coord (Obj β) 2 1
  have p := d.solution.rule.pass_strict h (source h l)
  have v := view_strict h l d.names (projection h l)
  exact (SigmaOne.matrix (Bounded.cut h (cap h) n)).strict.conj
    (((p.apply n.lift .last).conj (v.apply n.lift .last t.lift)).ex)

theorem valid (a : StrictCofinalityIndex β) : d.R (obj h a) (d.H a) :=
  ⟨obj_cut h a, _, (d.atStage a).pass,(d.atStage a).view⟩

theorem at_time {H : Obj β} (a : StrictCofinalityIndex β) (v : d.R (obj h a) H) : H = d.H a := by
  obtain ⟨_,G,g,q⟩ := v
  obtain rfl := (g.solves d.solution.rule).unique h (a.property.trans_le (cap h))
    ((d.atStage a).pass.solves d.solution.rule)
  exact q.unique h l d.names (projection h l) (d.atStage a).view

variable {a b : StrictCofinalityIndex β}

theorem present (m : b < a) : Mem (d.row b) (d.H a) := by
  have z := (obj_mem h _ _).mpr m
  have g := (d.prior_of_pass (d.atStage a).pass).mpr ⟨z,(d.atStage b).record⟩
  exact ((d.atStage a).view.row h l (projection h l) g z).mpr
    ((project_iff h).mpr ⟨_,(d.atStage b).onRow,rfl⟩)

theorem read (m : Mem z (d.H a)) : ∃ b < a, z = d.row b := by
  obtain ⟨i,p,q,_,rfl⟩ := (d.atStage a).view.2.1.1 _ m
  obtain ⟨b,rfl⟩ := of_cut h ((obj_cut h a).of_mem p)
  have r := (obj_mem h _ _).mp p
  have e : RowAt (d.H a) (obj h b) q := m
  refine ⟨b,r,?_⟩
  exact congrArg _ (((d.past a).rows _ p).unique e (d.present r))

end OrdinalRecursion.Splitting.LowPriority.Setup
