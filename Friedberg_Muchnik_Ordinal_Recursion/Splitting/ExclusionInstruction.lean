module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ExclusionEvaluation
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Transfinite

namespace OrdinalRecursion.Splitting.Friedman.Visit

@[expose] public section

open Ordinal Order High Coding

universe u

variable {Γ : Type (u + 1)} {σ : Scope Γ (Obj height.{u})}
  {I X : Γ → Obj height} {i H y : Obj height.{u}}

noncomputable def read : Slot → Obj height.{u} → Obj height
  | .test, x => fst x
  | .source, x => fst (snd x)
  | .factor false, x => fst (snd (snd x))
  | .factor true, x => snd (snd (snd x))

noncomputable def decode (i x : Obj height.{u}) : Data.{u} :=
  ⟨i,bound i,fst x,fst (snd x),fun j => read j (snd (snd x))⟩

theorem simple_decode (i : Simple σ I) (x : Simple σ X) :
    Data.SimpleData σ (fun w => decode (I w) (X w)) := by
  have t := simple_snd (simple_snd x)
  refine ⟨i,simple_bound i,simple_fst x,simple_fst (simple_snd x),?_⟩
  intro j
  cases j with
  | test => exact simple_fst t
  | source => exact simple_fst (simple_snd t)
  | factor b =>
    cases b
    · exact simple_fst (simple_snd (simple_snd t))
    · exact simple_snd (simple_snd (simple_snd t))

def Old (H x : Obj height.{u}) :=
  ∃ i k w, RowAt H i k ∧ names k w ∧ Mem x (decode i (fst w)).result

def Flag (H x : Obj height.{u}) :=
  ∃ k w, RowAt H (snd x) k ∧ names k w ∧ Mem (fst x) (decode (snd x) (fst w)).raised

theorem old_native : Native2 Mem Old.{u} := by
  let s := coords (α := Obj height.{u}) 2
  have c := @Term.coord (Obj height.{u}) 2
  have i := (Term.last (v := s)).lift.lift
  have k := (Term.last (v := Bind s)).lift
  have d := simple_decode i.simple (simple_fst Term.last.simple)
  exact ((SigmaOne.matrix (Bounded.rowAt (c 0).lift.lift.lift i k)).conj
    ((shown.native.apply k .last).conj
      (.matrix ((c 1).lift.lift.lift.simple.mem d.result)))).ex.ex.ex

theorem flag_native : Native2 Mem Flag.{u} := by
  have c := @Term.coord (Obj height.{u}) 2
  have k := (Term.last (v := coords (α := Obj height.{u}) 2)).lift
  have x := (c 1).lift.lift.simple
  have d := simple_decode (simple_snd x) (simple_fst Term.last.simple)
  exact ((SigmaOne.matrix (Short.simple_row (c 0).lift.lift.simple (simple_snd x) k.simple)).conj
    ((shown.native.apply k .last).conj (.matrix ((simple_fst x).mem d.raised)))).ex.ex

def Instruction (i H x : Obj height.{u}) :=
  let d := decode i x
  Trace Flag true H (block d.N) d.flags ∧ Trace Old true H (block d.N) d.past ∧
    Truth .test d.N (d.eval .test) ∧ Truth .source d.N (d.eval .source) ∧
    Truth (.factor false) d.N (d.eval (.factor false)) ∧
    Truth (.factor true) d.N (d.eval (.factor true))

theorem instruction_strict : Strict3 Mem Instruction.{u} := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have c := @Term.coord (Obj height.{u}) 3
  have d := simple_decode (c 0).simple (c 2).simple
  have b := Long.simple_product d.N (Term.param time).simple
  have q (j : Slot) := truth_strict j d.N (d.eval j)
  exact (trace_strict flag_native true (c 1).simple b d.flags).conj
    ((trace_strict old_native true (c 1).simple b d.past).conj
      ((q .test).conj ((q .source).conj ((q (.factor false)).conj (q (.factor true))))))

theorem instruction_total (i H : Obj height.{u}) (c : Cut (kappa height) i) :
    ∃ y, Instruction i H y := by
  obtain ⟨n,rfl⟩ := Schedule.of_cut limit c
  have b : Cut alpha (bound (stamp n)) := bound_row n
  obtain ⟨f,u⟩ := trace_exists flag_native true H _ (block_small b)
  obtain ⟨p,m⟩ := trace_exists old_native true H _ (block_small b)
  choose v e using truth_exists b
  refine ⟨Eval.triple f p (Eval.quadruple (v .test) (v .source) (v (.factor false))
    (v (.factor true))),?_⟩
  simp only [Instruction,decode,read,Eval.triple,Eval.quadruple,fst_pair,snd_pair]
  exact ⟨u,m,e _,e _,e _,e _⟩

theorem run_exists : ∃ R, Transfinite.Certificates Instruction.{u} R names :=
  Transfinite.certified_named limit shown instruction_strict instruction_total

noncomputable def histories := run_exists.{u}.choose

theorem run : Transfinite.Certificates Instruction.{u} histories names :=
  run_exists.choose_spec

noncomputable def output (n : Coding.Stage.{u}) :=
  (run.output_total limit _ (Schedule.obj_cut limit n)).choose

noncomputable def state (n : Coding.Stage.{u}) := decode (stamp n) (output n)

theorem output_at (n : Coding.Stage.{u}) : Transfinite.Output names histories (stamp n) (output n) :=
  (run.output_total limit _ (Schedule.obj_cut limit n)).choose_spec.1

theorem instruction (n : Coding.Stage.{u}) (h : histories (stamp n) H) :
    Instruction (stamp n) H (output n) :=
  run.output_step h (output_at n)

theorem good (n : Coding.Stage.{u}) : (state n).Good := by
  obtain ⟨H,p,_⟩ := run.total _ (Schedule.obj_cut limit n)
  have t := (instruction n p).2.2
  refine ⟨bound_row n,stamp_time n,?_⟩
  intro j
  cases j with
  | test => exact t.1
  | source => exact t.2.1
  | factor i =>
    cases i
    · exact t.2.2.1
    · exact t.2.2.2

end
end OrdinalRecursion.Splitting.Friedman.Visit
