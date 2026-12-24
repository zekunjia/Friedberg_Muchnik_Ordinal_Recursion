module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RealizationRun
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Monotone

namespace OrdinalRecursion.Splitting.Friedman.Coding

@[expose] public section

open Ordinal Order Schedule

universe u

open High

namespace Machine

variable {F : Obj height.{u} → Prop} (d : Machine F) {m n : Stage.{u}}
  {x r s U W Y q j : Obj height.{u}}

def Large (n : Stage.{u}) (W : Obj height) :=
  Batch.Large limit cof_below d.L d.T d.z (zeroObj limit) (stamp (d.rank n)) W

theorem large_mono (l : n ≤ m) (sub : Included W Y) (p : d.Large m W) : d.Large n Y :=
  Long.large_mono limit cof_below d.solution.env.live d.scale (d.rank_mono l) sub p

def Enabled (n : Stage.{u}) (W : Obj height) :=
  W = tail (stamp n) ∨ ∃ r s, Mem r (bound (stamp n)) ∧
    Mem s (stamp (next limit n)) ∧ F (Eval.pair r s) ∧ W = tile (d.B n) r s

def Paid (n : Stage.{u}) (x : Obj height) :=
  Batch.Omitted (Request d.E) d.J (d.value n) (zeroObj limit) x

def Earlier (n : Stage.{u}) (x : Obj height) :=
  d.O d.z (d.step n).H (zeroObj limit) x

def A₀ := d.A (zeroObj limit)

theorem earlier (n : Stage.{u}) (x : Obj height) :
    d.Earlier n x ↔ x = oneObj limit ∨ ∃ m < n, d.Paid m x := by
  rw [Earlier, d.solution.earlier _ _ _ _ (obj_cut limit n) (d.step n).pass]
  apply or_congr_right
  constructor
  · rintro ⟨_,_,p,a⟩
    obtain ⟨m,l,rfl,rfl⟩ := d.prior.mp p
    exact ⟨m,l,a⟩
  · rintro ⟨m,l,a⟩
    exact ⟨_,_,d.prior.mpr ⟨m,l,rfl,rfl⟩,a⟩

theorem account (x : Obj height) : d.A₀ x ↔
    Mem x rows ∧ x ≠ oneObj limit ∧ ∀ n, ¬d.Paid n x := by
  constructor
  · intro a
    have c := d.solution.below _ _ a
    have no := mt (d.solution.account (zeroObj limit) x c).mpr (not_not.mpr a)
    rw [projectum_eq] at c
    exact ⟨c, fun e => no (.inl e), fun n p => no (.inr ⟨_,_,d.record n,p⟩)⟩
  · rintro ⟨c,e,b⟩
    by_contra h
    obtain e' | ⟨_,_,p,u⟩ := (d.solution.account _ x (row_cut c)).mp h
    · exact e e'
    obtain ⟨n,rfl,rfl⟩ := d.record_iff.mp p
    exact b n u

theorem recorded (n : Stage.{u}) (r s : Obj height) :
    RowAt (d.step n).V r s ↔ Mem r (bound (stamp n)) ∧ Mem s (stamp (next limit n)) ∧
      F (Eval.pair r s) := by
  obtain ⟨_,b,rfl,e,p⟩ := (d.step n).plan.2.2
  obtain ⟨a,rfl⟩ := of_time p.2.1
  obtain rfl := (successor_at limit n a).mp e
  exact (p.2.2 _).trans ((and_congr ZFSet.pair_mem_prod Iff.rfl).trans and_assoc)

theorem slot (w : d.Enabled n W) (u : d.E q U) (c : Mem q (bound (stamp n))) :
    ∃ j, Mem j (fst (d.B n)) ∧ Request d.E (d.B n) j (stamp (d.rank n))
      (zeroObj limit) (meet W U) := by
  rcases w with rfl | ⟨r,s,cr,cs,p,rfl⟩
  · have b := box_mem (Decision.zero_mem_two limit) c c c
    have t := request_exists (E := d.E) (w := (d.step n).w) (G := (d.step n).G)
      (V := (d.step n).V) (U := U) b
      (.inl (by simp only [Eval.quadruple, fst_pair]))
      (by simpa only [Eval.quadruple,snd_pair] using u) (stamp (d.rank n))
    simp only [area, Eval.quadruple, date_pack, fst_pair, Long.branch, ite_true] at t
    exact t
  · have bs : Mem s (bound (stamp n)) := by
      obtain ⟨m,l,rfl⟩ := (within limit).mp cs
      have le : m.val ≤ n.val := lt_succ_iff.mp (show m.val < succ n.val from l)
      exact bound_mono (n := m) (m := n) le _ (stamp_below m)
    have b := box_mem (Decision.one_mem_two limit) cr bs c
    have t := request_exists (E := d.E) (w := (d.step n).w) (G := (d.step n).G)
      (V := (d.step n).V) (U := U) b
      (.inr (by simp only [Eval.quadruple,fst_pair,snd_pair,table_pack]
                exact (d.recorded _ _ _).mpr ⟨cr,cs,p⟩))
      (by simpa only [Eval.quadruple,snd_pair] using u) (stamp (d.rank n))
    simp only [area, Eval.quadruple, fst_pair, snd_pair] at t
    simp only [Long.branch, ite_eq_right (zero_ne_one limit).symm] at t
    exact t

theorem paid (w : d.Enabled n W) (u : d.E q U) (c : Mem q (bound (stamp n)))
    (p : d.Large n (meet W U)) : ∃ x, Mem x U ∧ d.Paid n x := by
  obtain ⟨j,hj,rq⟩ := d.slot w u c
  obtain ⟨⟨Y,v,_⟩,t⟩ := d.solution.answer _ _ _ _ _ _ _ _ _ _ _ (obj_cut limit n)
    (d.step n).pass (d.step n).installed hj rq
  have a := t Y v
  have ne : ∃ x, Mem x Y := by
    by_contra! empty
    exact a.acts p (obj_ext fun x => iff_of_false (empty x) (mem_not_zero limit x))
  obtain ⟨x,m⟩ := ne
  exact ⟨x, (mem_meet.mp (a.subset m)).2, _,_,_,_,_,_,_,_,_,rfl,hj,rq,v,m⟩

theorem source (p : d.Paid n x) :
    ∃ W, d.Enabled n W ∧ Mem x W ∧
      ∀ q U, d.E q U → Mem q (bound (stamp n)) → Mem x U → d.Large n (meet W U) := by
  obtain ⟨B,r,a,b,c,e,j,W,Y,h,hj,rq,v,m⟩ := p
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := Batch.record_inj.mp h
  have t := (d.solution.answer _ _ _ _ _ _ _ _ _ _ _ (obj_cut limit n)
    (d.step n).pass (d.step n).installed hj rq).2 Y v
  obtain ⟨_,_,y,U,_,_,ok,_,rfl⟩ := rq
  refine ⟨area (d.B n) y, ?_, (mem_meet.mp (t.subset m)).1, ?_⟩
  · unfold area Long.branch
    split
    · exact .inl (by rw [B,date_pack])
    · next ne =>
      have a := ok.resolve_left ne
      rw [B, table_pack, recorded] at a
      exact .inr ⟨_,_,a.1,a.2.1,a.2.2,rfl⟩
  · intro q Z u hq z
    have a : Mem q (fst (d.B n)) := by
      rw [B,pack,fst_pair]
      exact Long.boxBound_extends limit cof_below 3 (row_cut (bound_row n)) hq
    have g : Restrain d.E (d.B n) q (stamp (d.rank n)) (zeroObj limit) Z :=
      ⟨rfl, by rw [B,date_pack]; exact hq, u⟩
    by_contra bad
    exact t.avoids _ _ a g (fun l => bad (d.large_mono le_rfl (fun _ mz => mem_meet.mpr
      ⟨(mem_meet.mp (mem_meet.mp mz).1).1,(mem_meet.mp mz).2⟩) l)) x m z

end Machine

end
end OrdinalRecursion.Splitting.Friedman.Coding
