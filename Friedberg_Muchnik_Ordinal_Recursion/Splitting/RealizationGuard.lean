module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RealizationQuestions

namespace OrdinalRecursion.Splitting.Friedman.Coding

@[expose] public section

open Ordinal Order Schedule

universe u

open High

namespace Machine

variable {F : Obj height.{u} → Prop} (d : Machine F) {m n : Stage.{u}}
  {x r s U W Y q j : Obj height.{u}}

variable {Q : Obj height.{u}}

def Guard (n : Stage.{u}) (U : Obj height) :=
  Included U rows ∧ negative (d.Earlier n) U ∧ ¬d.Large n (meet (tail (stamp n)) U)

theorem question_row (t : d.Question (d.B n) U Q) (a : Mem r (bound (stamp n))) (k : Stage.{u}) :
    RowAt Q r (stamp k) ↔ d.Large (max n k) (meet (tile (d.B n) r (stamp k)) U) := by
  have b : Mem (Eval.pair r (stamp k)) (block (bound (date (d.B n)))) := by
    rw [B,date_pack]
    exact productObj_iff.mpr ⟨_,_,rfl,a,stamp_time _⟩
  exact (t.2 _).trans ((and_iff_right b).trans (d.test_eq _ _ _ _))

theorem no_paid (a : positive d.A₀ U) (e : d.E q U) (b : Mem q (bound (stamp n)))
    (w : d.Enabled n W) : ¬d.Large n (meet W U) := by
  intro h
  obtain ⟨x,y,p⟩ := d.paid w e b h
  exact ((d.account _).mp (a _ y)).2.2 n p

theorem guard_of_positive (a : positive d.A₀ U) (e : d.E q U) (b : Mem q (bound (stamp n))) :
    d.Guard n U := by
  refine ⟨fun _ m => ((d.account _).mp (a _ m)).1, ?_, d.no_paid a e b (.inl rfl)⟩
  intro x m p
  have h := (d.account _).mp (a _ m)
  obtain eq | ⟨i, _,v⟩ := (d.earlier _ _).mp p
  · exact h.2.1 eq
  · exact h.2.2 i v

theorem success_of_positive (a : positive d.A₀ U) (e : d.E q U) (b : Mem q (bound (stamp n)))
    (t : d.Question (d.B n) U Q) : Success F Q := by
  have sub : Fits Q (stamp n) := by
    intro x m
    have g := ((t.2 x).mp m).1
    rw [B,date_pack] at g
    exact g
  refine ⟨fits_iff.mpr ⟨n,sub⟩, ?_⟩
  intro x mx fx
  obtain ⟨r,s,rfl,mr,ms⟩ := productObj_iff.mp (sub x mx)
  obtain ⟨k,rfl⟩ := of_time ms
  have nl : n ≤ max n k := le_max_left _ _
  have kl : k ≤ max n k := le_max_right _ _
  have p := (d.question_row t mr k).mp mx
  exact d.no_paid a e (bound_mono nl _ b) (.inr
    ⟨r,stamp k,bound_mono nl _ mr,(obj_mem limit _ _).mpr (kl.trans_lt (next_gt limit _)),fx,
      d.tile_stable mr (bound_mono nl _ mr) _⟩) p

theorem paid_tile (h : d.Guard n U) (l : n ≤ m)
    (mr : Mem r (bound (stamp m))) (ms : Mem s (stamp (next limit m)))
    (p : d.Large m (meet (tile (d.B m) r s) U)) (t : d.Question (d.B n) U Q) :
    RowAt Q r s := by
  obtain ⟨k,hk,rfl⟩ := (within limit).mp ms
  have km : k.val ≤ m.val := lt_succ_iff.mp (show k.val < succ m.val from hk)
  have c : Mem r rows := (show Cut alpha _ from bound_row m).of_mem mr
  obtain ⟨i,e,b⟩ := entry_spec c
  by_cases a : Mem r (bound (stamp n))
  · apply (d.question_row t a k).mpr
    rw [d.tile_stable a mr]
    exact d.large_mono (max_le l km) (fun _ g => g) p
  · have lt := lt_of_not_ge (mt (b _).mpr a)
    have t₁ : Mem (stamp n) (entry r) := by rw [e]; exact (obj_mem limit _ _).mpr lt
    have t₂ : Cut (projectum height) (columnAt (d.B m) (entry r)) := by
      rw [e,d.columnAt_stamp ((b _).mp mr)]
      exact (d.step i).plan.1.1
    have sub := tile_tail c (stamp_time k) t₁ t₂
    exact (h.2.2 (d.large_mono l (fun _ z => mem_meet.mpr
      ⟨sub _ (mem_meet.mp z).1,(mem_meet.mp z).2⟩) p)).elim

theorem positive_of_success (e : d.E q U) (b : Mem q (bound (stamp n))) (h : d.Guard n U)
    (t : d.Question (d.B n) U Q) (s : Success F Q) : positive d.A₀ U := by
  intro x mx
  have a := h.2.1 x mx
  rw [d.earlier] at a
  refine (d.account _).mpr ⟨h.1 _ mx,fun z => a (.inl z),?_⟩
  intro m v
  rcases lt_or_ge m n with lt | l
  · exact a (.inr ⟨m,lt,v⟩)
  obtain ⟨W,w,_,g⟩ := d.source v
  have p := g q U e (bound_mono l _ b) mx
  rcases w with rfl | ⟨r,k,mr,ms,f,rfl⟩
  · exact h.2.2 (d.large_mono l (fun _ z => mem_meet.mpr
      ⟨tail_antitone l _ (mem_meet.mp z).1,(mem_meet.mp z).2⟩) p)
  · exact s.2 _ (d.paid_tile h l mr ms p t) f

end Machine

end
end OrdinalRecursion.Splitting.Friedman.Coding
