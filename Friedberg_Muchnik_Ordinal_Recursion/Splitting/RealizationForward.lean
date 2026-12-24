module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RealizationTiles

namespace OrdinalRecursion.Splitting.Friedman.Coding

@[expose] public section

open Ordinal Order Schedule

universe u

open High

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj height.{u})}
  {T D : Γ → Obj height} {x P B : Obj height.{u}}

noncomputable def support (B P : Obj height.{u}) :=
  Long.select limit rows (fun x => ∃ y, Mem y P ∧ Mem x (tile B (fst y) (snd y)))

theorem simple_support (b : Simple v T) (p : Simple v D) :
    Simple v (fun z => support (T z) (D z)) :=
  Long.simple_select limit (P := fun z x =>
    ∃ y, Mem y (D z) ∧ Mem x (tile (T z) (fst y) (snd y))) (Term.param rows).simple
    (p.lift.bex (Term.last.lift.simple.mem (simple_tile b.lift.lift
      (simple_fst Term.last.simple) (simple_snd Term.last.simple))))

theorem mem_support : Mem x (support B P) ↔ ∃ y, Mem y P ∧ Mem x (tile B (fst y) (snd y)) := by
  have b := (Term.param (v := coords (α := Obj height.{u}) 1) B).simple
  rw [support, Long.mem_select limit rows ((Term.param P).simple.bex
    ((Term.coord 0).lift.simple.mem (simple_tile b.lift (simple_fst Term.last.simple)
      (simple_snd Term.last.simple))))]
  refine and_iff_right_of_imp ?_
  rintro ⟨_,_,u⟩
  change Cut alpha x
  rw [← projectum_eq]
  exact Addresses.within limit cof_below le_rfl (tile_domain u)

def Fits (P i : Obj height.{u}) := Included P (block (bound i))

theorem bounded_fits (p : Simple v T) (a : Simple v D) :
    Bounded Mem v (fun z => Fits (T z) (D z)) :=
  bounded_included p (Long.simple_product (simple_bound a) (Term.param time).simple)

theorem fits_iff : Valid P ↔ ∃ n, Fits P (stamp n) := by
  constructor
  · rintro ⟨U,c,h⟩
    obtain ⟨n,t⟩ := below c
    refine ⟨n, fun x m => ?_⟩
    obtain ⟨r,s,rfl,a,b⟩ := productObj_iff.mp (h _ m)
    have y : Mem r (bound (stamp n)) := by
      rw [bound_eq] at t ⊢
      exact (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans a t
    exact productObj_iff.mpr ⟨_,_,rfl,y,b⟩
  · rintro ⟨n,h⟩
    exact ⟨_,bound_row n,h⟩

namespace Machine

variable {F : Obj height.{u} → Prop} (d : Machine F) {n m : Stage.{u}} {Q U : Obj height.{u}}

theorem stable_support (a : Fits P (stamp n)) (b : Fits P (stamp m)) :
    support (d.B n) P = support (d.B m) P := by
  apply obj_ext
  intro x
  rw [mem_support,mem_support]
  apply exists_congr
  intro y
  apply and_congr_right
  intro z
  obtain ⟨r,s,rfl,t,_⟩ := productObj_iff.mp (a _ z)
  have u : Mem r (bound (stamp m)) := (ZFSet.pair_mem_prod.mp (b _ z)).1
  rw [fst_pair,d.tile_stable t u]

theorem support_iff (a : Fits P (stamp n)) :
    positive d.A₀ (support (d.B n) P) ↔ negative F P := by
  constructor
  · intro h y v
    obtain ⟨r,s,rfl,t,u⟩ := productObj_iff.mp (a _ v)
    apply (d.tile_iff t u).mp
    intro x m
    exact h _ (mem_support.mpr ⟨_,v, by rwa [fst_pair,snd_pair]⟩)
  · intro h x v
    obtain ⟨y,z,e⟩ := mem_support.mp v
    obtain ⟨r,s,rfl,t,u⟩ := productObj_iff.mp (a _ z)
    rw [fst_pair,snd_pair] at e
    exact (d.tile_iff t u).mpr (h _ z) _ e

def Forward (P U : Obj height.{u}) :=
  ∃ i X, d.Record i X ∧ Fits P i ∧ U = support (fst (fst X)) P

theorem record_strict : StrictGraph Mem d.Record :=
  RecordRule.strict limit d.names _ d.solution.rule

theorem forward_strict : StrictGraph Mem d.Forward := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have i := (Term.last (v := coords (α := Obj height.{u}) 2)).lift
  have p := (@Term.coord (Obj height.{u}) 2 0).lift.lift.simple
  exact ((d.record_strict.apply i .last).conj (SigmaOne.matrix
    ((bounded_fits p i.simple).conj ((Term.coord 1).lift.lift.simple.eq
      (simple_support (simple_fst (simple_fst Term.last.simple)) p)))).strict).ex.ex

theorem forward_iff : d.Forward P U ↔ ∃ n, Fits P (stamp n) ∧ U = support (d.B n) P := by
  constructor
  · rintro ⟨_,_,h,a,rfl⟩
    obtain ⟨n,rfl,rfl⟩ := d.record_iff.mp h
    exact ⟨n,a,by rw [value,Batch.record,Eval.quintuple,fst_pair,fst_pair]⟩
  · rintro ⟨n,a,rfl⟩
    exact ⟨_,_,d.record n,a,by rw [value,Batch.record,Eval.quintuple,fst_pair,fst_pair]⟩

theorem forward_total (a : Valid P) : ∃! U, d.Forward P U := by
  obtain ⟨n,p⟩ := fits_iff.mp a
  refine ⟨_, d.forward_iff.mpr ⟨n,p,rfl⟩, ?_⟩
  intro U b
  obtain ⟨m,q,rfl⟩ := d.forward_iff.mp b
  exact d.stable_support q p

theorem forward_result (P : Obj height.{u}) :
    Success F P ↔ ∃ U, d.Forward P U ∧ positive d.A₀ U := by
  constructor
  · rintro ⟨a,q⟩
    obtain ⟨n,p⟩ := fits_iff.mp a
    exact ⟨_, d.forward_iff.mpr ⟨n,p,rfl⟩, (d.support_iff p).mpr q⟩
  · rintro ⟨U,h,q⟩
    obtain ⟨n,p,rfl⟩ := d.forward_iff.mp h
    exact ⟨fits_iff.mpr ⟨n,p⟩, (d.support_iff p).mp q⟩

end Machine

end
end OrdinalRecursion.Splitting.Friedman.Coding
