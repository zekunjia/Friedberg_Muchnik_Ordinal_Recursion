module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.BalanceDiagonal
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FamilyDegrees
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Joint
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanRealization

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Balance

open Ordinal Order High Coding Visit Eval Schedule

universe u

variable {Γ : Type (u + 1)} {σ : Scope Γ (Obj height.{u})}
  {A X Y Z K I : Γ → Obj height}
  {a b r k x y z i t u v N T Q H : Obj height.{u}} {n m j : Coding.Stage.{u}}

def Choice (P Q : Obj height.{u}) :=
  ∃ r k, Mem r rows ∧ Visit.Probe r k ∧ Visit.names k P ∧ Q = pair (wholeRow r) (wholeRow r)

theorem choice_strict : StrictGraph Mem Choice.{u} := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have c := @Term.coord (Obj height.{u}) 2
  have r := (Term.last (v := coords (α := Obj height.{u}) 2)).lift
  have t := simple_wholeRow r.simple
  have e := (c 1).lift.lift.simple.eq (simple_pair t t)
  have k := shown.native.apply .last (c 0).lift.lift
  exact (SigmaOne.strict (((SigmaOne.matrix (Bounded.mem r (.param rows))).conj
    ((SigmaOne.matrix (bounded_probe r.simple Term.last.simple)).conj
      (k.conj (.matrix e)))).ex.ex))

theorem complete : Offers (positive (diagonal limit.{u}))
    (Together (Success (Lost false)) (Success (Lost true))) := by
  refine ⟨Choice,choice_strict,fun P => ?_⟩
  constructor
  · intro u
    obtain ⟨k,w⟩ := shown.list.onto P
    have h := shown.list.domain _ _ w
    rw [projectum_eq] at h
    obtain ⟨r,_,c,g⟩ := match_probe (matrix false) yes_strict h (bit_row false)
    exact ⟨_,⟨r,k,c.1,g,w,rfl⟩,together_pair.mpr ⟨survives c g w u false,survives c g w u true⟩⟩
  · rintro ⟨_,⟨r,k,c,g,p,rfl⟩,w⟩
    exact positive_diagonal_of_success c g p
      fun s => by cases s; exact (together_pair.mp w).1; exact (together_pair.mp w).2

theorem split {D : Obj height.{u} → Prop} (n : Native1 Mem D)
    (m : Native1 Mem (fun x => ¬ D x)) (w : Weak Mem (diagonal limit) D) :
    ∃ X, NontrivialDegreeSplitting limit (diagonal limit) X ∧ ∀ i, StrictlyBelow D (X i) := by
  have all (i : Bool) : ∃ X, Represents D (Success (Lost i)) X := by
    obtain ⟨A,a,_⟩ := (matrix i).realize
    exact ⟨join limit D A,join_native limit n a.1,le_join_left limit,
      a.2.trans limit (positive_add limit n m w a.1)⟩
  choose X z using all
  have t := (z false).join limit (z true)
  have full := complete.trans limit t.2.2.1
  have k := (offers_iff limit n m w (diagonal_native limit) t.1).mp full
  obtain ⟨W,a,b⟩ := encode_failure limit (P := rows) shown.native
    (fun _ l => shown.total _ (row_cut l))
    (fun y => by
      obtain ⟨i,h⟩ := shown.list.onto y
      have v := shown.list.domain _ _ h
      rw [projectum_eq] at v
      exact ⟨i,v,h⟩) fired_strict
  have sp : NontrivialDegreeSplitting limit (diagonal limit) X := by
    refine ⟨fun i => (z i).1, fun i => ⟨diagonal_complete limit (z i).1,fun l => ?_⟩,
      (le_join_right limit).trans (k.trans (add_lower limit t.2.1).1),
      diagonal_complete limit t.1⟩
    apply incomplete b i
    have r := (join_le_iff limit).mpr ⟨(z i).2.1,(diagonal_complete limit a).trans l⟩
    exact ((offers_iff limit n m w a (z i).1).mpr (r.trans (le_join_right limit))).trans
      limit (z i).2.2.2
  exact ⟨X,sp,fun i => ⟨(z i).2.1,fun v => sp.incomparable limit i (v.trans (z _).2.1)⟩⟩

end OrdinalRecursion.Splitting.Friedman.Balance
