module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RealizationRegions

namespace OrdinalRecursion.Splitting.Friedman.Coding

@[expose] public section

open Ordinal Order Schedule

universe u

open High

variable {E : Obj height.{u} → Obj height → Prop} {B j i a k W U x : Obj height.{u}}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj height.{u})} {D X : Γ → Obj height}

noncomputable def area (B x : Obj height.{u}) :=
  Long.branch (fst x = zeroObj limit) (tail (date B))
    (tile B (fst (snd x)) (fst (snd (snd x))))

def Allowed (B x : Obj height.{u}) :=
  fst x = zeroObj limit ∨ RowAt (table B) (fst (snd x)) (fst (snd (snd x)))

theorem area_domain (e : Mem i (area B x)) : Addresses.Domain limit (projectum height) i := by
  unfold area Long.branch at e
  split at e
  · exact tail_domain e
  · exact tile_domain e

theorem simple_area (b : Simple v D) (x : Simple v X) :
    Simple v (fun z => area (D z) (X z)) :=
  Long.simple_branch ((simple_fst x).eq (Term.param _).simple) (simple_tail (simple_date b))
    (simple_tile b (simple_fst (simple_snd x)) (simple_fst (simple_snd (simple_snd x))))

theorem bounded_allowed (b : Simple v D) (x : Simple v X) :
    Bounded Mem v (fun z => Allowed (D z) (X z)) :=
  ((simple_fst x).eq (Term.param _).simple).disj
    (Short.simple_row (simple_snd (simple_snd (simple_snd (simple_snd b))))
      (simple_fst (simple_snd x)) (simple_fst (simple_snd (simple_snd x))))

def Request (E : Obj height.{u} → Obj height → Prop) (B j _a i W : Obj height) :=
  i = zeroObj limit ∧ Cut (projectum height) (bound (date B)) ∧
    ∃ x U, Mem x (Long.Box 3 (bound (date B))) ∧ j = Long.packBox limit cof_below 3 x ∧
      Allowed B x ∧ E (snd (snd (snd x))) U ∧ W = meet (area B x) U

def Restrain (E : Obj height.{u} → Obj height → Prop) (B j _a i U : Obj height) :=
  i = zeroObj limit ∧ Mem j (bound (date B)) ∧ E j U

def Blank (_B _j _U : Obj height.{u}) := False

theorem native_request (e : Presentation E) : Native5 Mem (Request E) := by
  have c := @Term.coord (Obj height.{u}) 5
  have x := (Term.last (v := coords (α := Obj height.{u}) 5)).lift.simple
  have b := (c 0).lift.lift.simple
  have d := simple_bound (simple_date (c 0).simple)
  have f := (SigmaOne.matrix (x.mem (Long.simple_box 3 d.lift.lift))).conj
    ((SigmaOne.matrix ((c 1).lift.lift.simple.eq
      (Long.simple_packBox limit cof_below 3 x))).conj
      ((SigmaOne.matrix (bounded_allowed b x)).conj
        ((e.native.on_simple (simple_snd (simple_snd (simple_snd x))) Term.last.simple).conj
          (.matrix ((c 4).lift.lift.simple.eq ((simple_area b x).meet Term.last.simple))))))
  exact (SigmaOne.matrix (.eq (c 3) (.param (zeroObj limit)))).conj
    ((SigmaOne.matrix (Long.simple_cut limit (projectum_le limit) d)).conj f.ex.ex)

theorem native_restrain (e : Presentation E) : Native5 Mem (Restrain E) := by
  have c := @Term.coord (Obj height.{u}) 5
  exact (SigmaOne.matrix (.eq (c 3) (.param (zeroObj limit)))).conj
    ((SigmaOne.matrix ((c 1).simple.mem (simple_bound (simple_date (c 0).simple)))).conj
      (e.native.apply (c 1) (c 4)))

theorem programs (e : Presentation E) : Batch.Programs limit (Request E) (Restrain E) Blank := by
  refine ⟨native_request e, native_restrain e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (SigmaOne.matrix (Bounded.mem (Term.coord 0) (Term.coord 0))).congr
      (fun w => iff_false_intro (irreflexive (w 0)))
  · rintro B j a i W k V _ _ _ ⟨rfl,c,x,U,m,rfl,_,u,rfl⟩ ⟨rfl,_,y,T,n,h,_,t,rfl⟩
    obtain rfl := Long.packBox_inj limit cof_below 3 c m n h
    obtain rfl := e.list.single _ _ _ u t
    exact ⟨rfl,rfl⟩
  · rintro _ _ _ _ _ _ _ _ _ _ ⟨rfl,_,m⟩ ⟨rfl,_,n⟩
    exact ⟨rfl, e.list.single _ _ _ m n⟩
  · exact fun _ _ _ _ _ _ v => False.elim v
  · rintro B j a i W _ _ _ ⟨rfl,_,x,U,_,_,_,_,rfl⟩
    exact ⟨Decision.zero_mem_two limit, fun _ h => area_domain (mem_meet.mp h).1⟩
  · rintro _ _ _ _ _ _ _ _ ⟨rfl,_⟩
    exact Decision.zero_mem_two limit

theorem request_exists {n : Stage.{u}} {w G V : Obj height}
    (mx : Mem x (Long.Box 3 (bound (stamp n)))) (ok : Allowed (pack (stamp n) w G V) x)
    (t : E (snd (snd (snd x))) U) (a : Obj height) :
    ∃ j, Mem j (fst (pack (stamp n) w G V)) ∧
      Request E (pack (stamp n) w G V) j a (zeroObj limit)
        (meet (area (pack (stamp n) w G V) x) U) := by
  refine ⟨Long.packBox limit cof_below 3 x, ?_, rfl, ?_, x, U, ?_, rfl, ok, t, rfl⟩
  · rw [pack, fst_pair]
    exact Long.packBox_mem limit cof_below 3 (row_cut (bound_row n)) mx
  · rw [date_pack]
    exact row_cut (bound_row n)
  · rw [date_pack]
    exact mx

theorem box_mem {n : Stage.{u}} {t r s q : Obj height}
    (a : Mem t (Decision.two limit)) (b : Mem r (bound (stamp n)))
    (c : Mem s (bound (stamp n))) (d : Mem q (bound (stamp n))) :
    Mem (Eval.quadruple t r s q) (Long.Box 3 (bound (stamp n))) :=
  productObj_iff.mpr ⟨_,_,rfl,two_below n _ a,
    productObj_iff.mpr ⟨_,_,rfl,b,productObj_iff.mpr ⟨_,_,rfl,c,d⟩⟩⟩

end
end OrdinalRecursion.Splitting.Friedman.Coding
