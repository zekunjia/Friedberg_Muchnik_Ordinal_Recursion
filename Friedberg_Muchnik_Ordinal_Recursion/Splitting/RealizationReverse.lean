module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RealizationGuard

namespace OrdinalRecursion.Splitting.Friedman.Coding

@[expose] public section

open Ordinal Order Schedule

universe u

open High

namespace Machine

variable {F : Obj height.{u} → Prop} (d : Machine F) {m n : Stage.{u}}
  {x r s U W Y q j : Obj height.{u}}

variable {Q P : Obj height.{u}}

def Check (i H U : Obj height.{u}) :=
  Included U rows ∧ negative (d.O d.z H (zeroObj limit)) U ∧
    ¬Batch.Large limit cof_below d.L d.T d.z (zeroObj limit) (d.sizeIndex i) (meet (tail i) U)

theorem check_stamp (n : Stage.{u}) : d.Check (stamp n) (d.step n).H U ↔ d.Guard n U := by
  rw [Check,sizeIndex_stamp]; rfl

theorem check_strict {Γ : Type (u + 1)} {v : Scope Γ (Obj height.{u})} {I H V : Γ → Obj height}
    (i : Term v I) (g : Term v H) (u : Term v V) :
    SigmaTwo Mem v (fun z => d.Check (I z) (H z) (V z)) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have bad := ((SigmaOne.matrix (Bounded.mem .last u.lift)).conj
    (d.solution.env.native.apply (.param d.z) g.lift (.param (zeroObj limit)) .last)).ex
  have neg : SigmaTwo Mem v (fun z => negative (d.O d.z (H z) (zeroObj limit)) (V z)) := by
    apply (SigmaTwo.rejection bad).congr
    intro z
    simp only [negative,not_exists,not_and]
  exact (SigmaOne.matrix (bounded_included u.simple (Term.param rows).simple)).strict.conj
    (neg.conj ((d.solution.env.not_large limit cof_below d.scale).on_simple
      (Term.param d.z).simple (Term.param (zeroObj limit)).simple (d.simple_sizeIndex i.simple)
      ((simple_tail i.simple).meet u.simple)).strict)

def Reverse (U Q : Obj height.{u}) :=
  ∃ q i H X, d.E q U ∧ i = entry q ∧ d.Pass i H ∧ d.Record i X ∧
    d.Check i H U ∧ d.Question (fst (fst X)) U Q

theorem reverse_strict : StrictGraph Mem d.Reverse := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  let v := coords (α := Obj height.{u}) 2
  have u := (@Term.coord (Obj height.{u}) 2 0).lift.lift.lift.lift
  have a := (@Term.coord (Obj height.{u}) 2 1).lift.lift.lift.lift
  have q := (Term.last (v := v)).lift.lift.lift
  have i := (Term.last (v := Bind v)).lift.lift
  have g := (Term.last (v := Bind (Bind v))).lift
  have x := Term.last (v := Bind (Bind (Bind v)))
  have eq := SigmaOne.matrix (i.simple.eq (simple_entry q.simple))
  have pass := (d.solution.rule.pass_strict limit (projectumObj limit cof_below)).apply i g
  have t := d.question_strict (simple_fst (simple_fst x.simple)) u.simple a.simple
  exact ((d.names.native.apply q u).strict.conj (eq.strict.conj (pass.conj
    ((d.record_strict.apply i x).conj ((d.check_strict i g u).conj t))))).ex.ex.ex.ex

theorem reverse_iff :
    d.Reverse U Q ↔ ∃ q n, d.E q U ∧ entry q = stamp n ∧ d.Guard n U ∧ d.Question (d.B n) U Q := by
  constructor
  · rintro ⟨q,i,H,X,e,v,a,p,b,t⟩
    obtain ⟨n,rfl,rfl⟩ := d.record_iff.mp p
    obtain rfl := (d.pass_total n).unique a (d.step n).pass
    rw [value,Batch.record,Eval.quintuple,fst_pair,fst_pair] at t
    exact ⟨q,n,e,v.symm,(d.check_stamp _).mp b,t⟩
  · rintro ⟨q,n,e,v,a,t⟩
    refine ⟨q,_,_,_,e,v.symm,(d.step n).pass,d.record n,(d.check_stamp _).mpr a,?_⟩
    rw [value,Batch.record,Eval.quintuple,fst_pair,fst_pair]
    exact t

theorem reverse_single (p : d.Reverse U P) (t : d.Reverse U Q) : P = Q := by
  obtain ⟨q,n,e,u,_,p⟩ := d.reverse_iff.mp p
  obtain ⟨r,m,v,w,_,t⟩ := d.reverse_iff.mp t
  obtain rfl := (d.names.inverse _).unique e v
  obtain rfl := (obj_eq limit _ _).mp (u.symm.trans w)
  exact (d.question_total _ _).unique p t

theorem reverse_result (U : Obj height.{u}) :
    positive d.A₀ U ↔ ∃ Q, d.Reverse U Q ∧ Success F Q := by
  constructor
  · intro h
    obtain ⟨q,e,_⟩ := d.names.inverse U
    have c := d.names.list.domain _ _ e
    rw [projectum_eq] at c
    obtain ⟨n,u,t⟩ := entry_spec c
    have b := (t n).mpr le_rfl
    obtain ⟨Q,s,_⟩ := d.question_total n U
    exact ⟨Q,d.reverse_iff.mpr ⟨q,n,e,u,d.guard_of_positive h e b,s⟩,d.success_of_positive h e b s⟩
  · rintro ⟨Q,p,h⟩
    obtain ⟨q,n,e,u,t,g⟩ := d.reverse_iff.mp p
    have c := d.names.list.domain _ _ e
    rw [projectum_eq] at c
    obtain ⟨m,v,b⟩ := entry_spec c
    obtain rfl := (obj_eq limit _ _).mp (u.symm.trans v)
    exact d.positive_of_success e ((b _).mpr le_rfl) t g h

end Machine

end
end OrdinalRecursion.Splitting.Friedman.Coding
