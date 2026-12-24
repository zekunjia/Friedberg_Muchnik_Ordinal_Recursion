module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RealizationForward

namespace OrdinalRecursion.Splitting.Friedman.Coding

@[expose] public section

open Ordinal Order Schedule

universe u

open High

namespace Machine

variable {F : Obj height.{u} → Prop} (d : Machine F) {m n : Stage.{u}}
  {x r s U W Y q j : Obj height.{u}}

def RankAt (i y : Obj height.{u}) := ∃ X, d.Record i X ∧ y = fst (snd (fst X))

theorem rank_strict : StrictGraph Mem d.RankAt := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  exact ((d.record_strict.apply (Term.coord 0).lift .last).conj (SigmaOne.matrix
    ((Term.coord 1).lift.simple.eq (simple_fst (simple_snd (simple_fst Term.last.simple))))).strict).ex

theorem rank_iff : d.RankAt (stamp n) x ↔ x = stamp (d.rank n) := by
  constructor
  · rintro ⟨X,p,rfl⟩
    obtain ⟨m,e,rfl⟩ := d.record_iff.mp p
    obtain rfl := (obj_eq limit _ _).mp e
    rw [value,Batch.record,Eval.quintuple,fst_pair,snd_pair,fst_pair]
  · intro e
    exact ⟨_,d.record n,by rw [value,Batch.record,Eval.quintuple,fst_pair,snd_pair,fst_pair,e]⟩

theorem rank_table : ∃ G, ∀ i y, RowAt G i y ↔ Mem i time ∧ Mem y time ∧ d.RankAt i y := by
  have c := TraceCarrier.cut limit.{u} (one_lt_alpha.trans_eq theta_eq.symm)
  obtain ⟨G,g⟩ := c.pairs limit cof_below c d.rank_strict
  refine ⟨G,fun i y => (g _).trans ?_⟩
  constructor
  · rintro ⟨_,_,e,a⟩
    obtain ⟨rfl,rfl⟩ := Eval.pair_eq.mp e
    exact a
  · exact fun a => ⟨_,_,rfl,a⟩

noncomputable def sizeIndex (i : Obj height.{u}) :=
  lookup limit time (RowAt d.rank_table.choose i)

theorem sizeIndex_stamp (n : Stage.{u}) : d.sizeIndex (stamp n) = stamp (d.rank n) :=
  lookup_eq limit (stamp_time _) ((d.rank_table.choose_spec _ _).mpr
    ⟨stamp_time n,stamp_time _,d.rank_iff.mpr rfl⟩)
    (fun _ _ e => d.rank_iff.mp ((d.rank_table.choose_spec _ _).mp e).2.2)

noncomputable def whenToTest (i x : Obj height.{u}) := Long.branch (Mem i x) x i

theorem whenToTest_eq (n m : Stage.{u}) :
    whenToTest (stamp n) (stamp m) = stamp (max n m) := by
  rcases lt_or_ge n m with l | l
  · simp only [whenToTest, Long.branch, ite_eq_left ((obj_mem limit _ _).mpr l), max_eq_right l.le]
  · simp only [whenToTest, Long.branch, ite_eq_right (mt (obj_mem limit _ _).mp l.not_gt),
      max_eq_left l]

def Test (a x : Obj height.{u}) :=
  Batch.Large limit cof_below d.L d.T d.z (zeroObj limit)
    (d.sizeIndex (whenToTest (date (fst a)) (snd x)))
    (meet (tile (fst a) (fst x) (snd x)) (snd a))

theorem test_eq (n m : Stage.{u}) (r U : Obj height) :
    d.Test (Eval.pair (d.B n) U) (Eval.pair r (stamp m)) ↔
      d.Large (max n m) (meet (tile (d.B n) r (stamp m)) U) := by
  simp only [Test, fst_pair, snd_pair, B, date_pack, whenToTest_eq, sizeIndex_stamp]
  rfl

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj height.{u})} {A Y P C : Γ → Obj height}

theorem simple_sizeIndex (a : Simple v A) : Simple v (fun z => d.sizeIndex (A z)) :=
  Simple.lookup limit (p := fun z => RowAt d.rank_table.choose (A z)) (Term.param time).simple
    (Short.simple_row (Term.param _).simple a.lift Term.last.simple)

theorem failure : Native2 Mem (fun a x => ¬d.Test a x) := by
  have c := @Term.coord (Obj height.{u}) 2
  have B := simple_fst (c 0).simple
  have s := simple_snd (c 1).simple
  have i := simple_date B
  have t := Long.simple_branch (i.mem s) s i
  exact (d.solution.env.not_large limit cof_below d.scale).on_simple
    (Term.param d.z).simple (Term.param (zeroObj limit)).simple (d.simple_sizeIndex t)
    ((simple_tile B (simple_fst (c 1).simple) s).meet (simple_snd (c 0).simple))

def Question (B U Q : Obj height.{u}) :=
  Mem (date B) time ∧ Exact (d.Test (Eval.pair B U)) (block (bound (date B))) Q

theorem question_total (n : Stage.{u}) (U : Obj height) : ∃! Q, d.Question (d.B n) U Q := by
  obtain ⟨V,_,t⟩ := words_trace d.failure false
  have a : Mem (date (d.B n)) time := by rw [B,date_pack]; exact stamp_time _
  have b : Cut alpha (bound (date (d.B n))) := by rw [B,date_pack]; exact bound_row _
  obtain ⟨h,e⟩ := t _ (block_small b) (Eval.pair (d.B n) U)
  simp only [SignedProp, Bool.false_eq_true, ↓reduceIte, not_not] at e
  obtain ⟨Q,p,u⟩ := h
  exact ⟨Q,⟨a,(e Q).mp p⟩,fun _ r => u _ ((e _).mpr r.2)⟩

theorem question_strict (b : Simple v A) (a : Simple v Y) (q : Simple v P) :
    SigmaTwo Mem v (fun z => d.Question (A z) (Y z) (P z)) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  obtain ⟨V,strict,t⟩ := words_trace d.failure false
  have c := @Term.coord (Obj height.{u}) 3
  have l : SigmaTwo Mem v (fun z => V (Eval.pair (A z) (Y z)) (block (bound (date (A z)))) (P z)) := by
    refine (strict (c 0) (c 1) (c 2)).subst_simple
      (f := fun z => ![Eval.pair (A z) (Y z),block (bound (date (A z))),P z]) ?_
    rintro _ ⟨i,rfl⟩
    exact Fin.cases (Eval.simple_pair b a) (fun j => Fin.cases
      (Long.simple_product (simple_bound (simple_date b)) (Term.param time).simple)
      (fun k => Fin.cases q (fun l => Fin.elim0 l) k) j) i
  refine ((SigmaOne.matrix ((simple_date b).mem (Term.param time).simple)).strict.conj l).congr ?_
  intro z
  apply and_congr_right
  intro h
  obtain ⟨n,e⟩ := of_time h
  have m : Cut alpha (bound (date (A z))) := by rw [e]; exact bound_row _
  simpa only [SignedProp, Bool.false_eq_true, ↓reduceIte, not_not] using
    (t _ (block_small m) (Eval.pair (A z) (Y z))).2 (P z)

end Machine

end
end OrdinalRecursion.Splitting.Friedman.Coding
