module

public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Realize
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.Assembled
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.Execution
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.Payments
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.Proposals
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.Screening

@[expose] public section

namespace OrdinalRecursion.Long.Run
open Order Ordinal Schedule High

universe u
variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {L : ObjRel4 β} {O : ObjRel4 β} {T : Ordinal.{u} → Ordinal.{u}}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}

variable {t : Labels h l ρ} {d : Displays h} {e : Evaluator h} {R : Run t d}
  {E A : Obj β → Obj β → Prop} {z : Obj β} {M : ObjRel3 β} {J : ObjRel3 β}
  {raw G S : StrictCofinalityIndex β → Obj β}

section
variable (p : ∀ n, R.Assembled e n (G n) (S n))
include p

theorem diagram : R.Layout G where
  bound n := by obtain ⟨_, _, _, r⟩ := (p n).completed; rw [r]; rfl
  time n := by obtain ⟨_, _, _, r⟩ := (p n).completed; rw [r]; rfl
  prev n := by obtain ⟨_, _, _, r⟩ := (p n).completed; rw [r]; rfl
  src n := by obtain ⟨_, _, _, r⟩ := (p n).completed; rw [r]; rfl
  dst n := by obtain ⟨_, _, _, r⟩ := (p n).completed; rw [r]; rfl
  level n := by obtain ⟨_, _, _, r⟩ := (p n).completed; rw [r]; rfl
  display n := by obtain ⟨_, _, _, r⟩ := (p n).completed; rw [r]; rfl
  cut n := by obtain ⟨_, _, _, r⟩ := (p n).completed; rw [r]; rfl
  opens n := by obtain ⟨_, _, _, r⟩ := (p n).completed; rw [r]; rfl
  oldBits n := by obtain ⟨_, _, _, r⟩ := (p n).completed; rw [r]; rfl
  archive n := by obtain ⟨_, _, _, r⟩ := (p n).completed; rw [r]; rfl
  rest n := by obtain ⟨_, _, _, r⟩ := (p n).completed; rw [r]; rfl
  columns n := by obtain ⟨_, _, _, r⟩ := (p n).completed; rw [r]; rfl
  big n := (p n).big
  history n := (p n).history

theorem lifetime_tables : R.Lifetimes G where
  toLayout := diagram p
  visits n := by obtain ⟨_, _, _, r⟩ := (p n).completed; rw [r]; rfl
  births n := by obtain ⟨_, _, _, r⟩ := (p n).completed; rw [r]; rfl

theorem proposals : R.Proposals G S e where
  life := lifetime_tables p
  pass n := (p n).pass
  tried n := (p n).completed.tried

theorem screening (m : R.Metadata) (a : Wired R e E T L O z A M J raw) : R.Screening G S where
  layout := diagram p
  keep n := (p n).completed.keep
  pass n := (p n).pass
  candidate := (proposals p).candidate m a
  bounds := (proposals p).bounds

theorem dynamics (m : R.Metadata) (a : Wired R e E T L O z A M J raw)
    (scale : RegularScale β T) : R.Dynamics where
  column n := by rw [a.column]; exact t.col_cut _ _
  fresh := by
    intro un y b n visit x hx
    have eq := ((lifetime_tables p).visit_iff m).1 visit
    rw [input, branch, ite_eq_right un] at hx
    exact (p n).fresh _ _ _ x eq.2.2.2.1 hx
  visit := (lifetime_tables p).visit m
  primary := (lifetime_tables p).primary m
  visited := (lifetime_tables p).visited m
  birth := (lifetime_tables p).birth m
  reserve := (lifetime_tables p).reserve m
  candidate := (proposals p).candidate m a
  candidate_label := (proposals p).candidate_label
  eligible := (screening p m a).eligible m (by rw [a.live]; exact a.solution.env.live)
    (by rw [a.scale]; exact scale)
  eligible_label := (screening p m a).eligible_label

end

theorem obeys (a : Wired R e E T L O z A M J raw) (names : Presentation E)
    (scale : RegularScale β T) : Laws R (fun i => A (boolObj h i)) := by
  choose G S p using assemble a
  have m := (diagram p).metadata a names e.correct
  have dyn := dynamics p m a scale
  exact ⟨m, dyn, a.payments scale m dyn ((diagram p).connections a m dyn)⟩

theorem exists_run (t : Labels h l ρ) (d : Displays h) :
    ∃ (R : Run t d) (A : Bool → Obj β → Prop), Laws R A := by
  obtain ⟨E, p⟩ := presentation h l.1.le
  obtain ⟨T, s⟩ := l.scale h
  obtain ⟨e⟩ := evaluator h
  obtain ⟨L, O, env, g⟩ := Batch.realize h l p s (t.programs d)
  obtain ⟨z, A, M, J, a⟩ := g _ (t.instruction_strict d e p s env)
  obtain ⟨R, raw, f⟩ := execution t d e.mat p a (t.instruction_total d e p s env)
    (fun _ _ _ _ => t.prepares d e)
  exact ⟨R, _, obeys (e := e) f p s⟩

end OrdinalRecursion.Long.Run
