module

public import Friedberg_Muchnik_Ordinal_Recursion.Definability.Lookup
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Input
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Data
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Simple
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Syntax

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet High

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {U : Γ → Input β} {Y B Q R I X : Γ → Obj β}

namespace Input.SimpleFields

theorem candidate (u : Input.SimpleFields v U) (y : Simple v Y) (b : Simple v B)
    (q : Simple v Q) : Bounded Mem v (fun w => (U w).Candidate (Y w) (B w) (Q w)) :=
  (Eval.simple_triple y b q).mem u.cand

theorem eligible (u : Input.SimpleFields v U) (y : Simple v Y) (b : Simple v B)
    (q : Simple v Q) : Bounded Mem v (fun w => (U w).Eligible (Y w) (B w) (Q w)) :=
  (Eval.simple_triple y b q).mem u.elig

theorem was_bit (u : Input.SimpleFields v U) (m : Simple v R) (y : Simple v Y)
    (b : Simple v B) : Bounded Mem v (fun w => (U w).WasBit (R w) (Y w) (B w)) :=
  (Eval.simple_triple m y b).mem u.oldBits

theorem archived (u : Input.SimpleFields v U) (i : Simple v I) (q : Simple v Q) :
    Bounded Mem v (fun w => (U w).Archived (I w) (Q w)) :=
  (Eval.simple_pair i q).mem u.archive

theorem held (u : Input.SimpleFields v U) (i : Simple v I) (q : Simple v Q) :
    Bounded Mem v (fun w => (U w).Held (I w) (Q w)) :=
  (Eval.simple_pair i q).mem u.rest

theorem visited (u : Input.SimpleFields v U) (y : Simple v Y) (b : Simple v B) :
    Bounded Mem v (fun w => (U w).Visited (Y w) (B w)) :=
  (Eval.simple_pair y b).mem u.visits

end Input.SimpleFields

namespace Labels

variable (t : Labels h l ρ)

noncomputable def birth (_ : Labels h l ρ) (u : Input β) (y b : Obj β) : Obj β :=
  lookup h (point h ((kappa_spec h).1.trans_lt (l.proper h)))
    (fun r => RowAt u.births (Eval.pair y b) r)

noncomputable def col (_ : Labels h l ρ) (u : Input β) (r : Obj β) : Obj β :=
  lookup h (point h (l.proper h)) (fun w => RowAt u.columns r w)

theorem simple_birth (u : Input.SimpleFields v U) (y : Simple v Y) (b : Simple v B) :
    Simple v (fun w => t.birth (U w) (Y w) (B w)) :=
  Simple.lookup h (p := fun w r => RowAt (U w).births (Eval.pair (Y w) (B w)) r)
    (Term.param _).simple (Short.simple_row u.births.lift (Eval.simple_pair y.lift b.lift)
      Term.last.simple)

theorem simple_col (u : Input.SimpleFields v U) (r : Simple v R) :
    Simple v (fun w => t.col (U w) (R w)) :=
  Simple.lookup h (p := fun w a => RowAt (U w).columns (R w) a) (Term.param _).simple
    (Short.simple_row u.columns.lift r.lift Term.last.simple)

def Has (y b i M : Obj β) : Prop :=
  ∃ a, Cut (theta β) a ∧ ∃ V, Mem V (Marked.carrier h l) ∧ t.Spec y b i a M V

noncomputable def reportAt (y b i : Obj β) : Obj β :=
  lookup h (Marked.carrier h l) (t.Has y b i)

def ValidSide (y b i : Obj β) : Prop :=
  ∃ M, Mem M (Marked.carrier h l) ∧ t.Has y b i M

theorem bounded_has (y : Simple v Y) (b : Simple v B) (i : Simple v I) (x : Simple v X) :
    Bounded Mem v (fun w => t.Has (Y w) (B w) (I w) (X w)) :=
  (Term.param (point h (theta_mCardinal h l).1)).simple.bex
    ((Term.param (Marked.carrier h l)).simple.bex
      (t.simple_spec y.lift.lift b.lift.lift i.lift.lift (Term.last (v := v)).lift.simple
        x.lift.lift Term.last.simple))

theorem simple_reportAt (y : Simple v Y) (b : Simple v B) (i : Simple v I) :
    Simple v (fun w => t.reportAt (Y w) (B w) (I w)) :=
  Simple.lookup h (p := fun w => t.Has (Y w) (B w) (I w))
    (Term.param (Marked.carrier h l)).simple
    (t.bounded_has y.lift b.lift i.lift Term.last.simple)

theorem bounded_validSide (y : Simple v Y) (b : Simple v B) (i : Simple v I) :
    Bounded Mem v (fun w => t.ValidSide (Y w) (B w) (I w)) :=
  (Term.param (Marked.carrier h l)).simple.bex
    (t.bounded_has y.lift b.lift i.lift Term.last.simple)

variable {y : Block β} {b : Set.Iio ρ} {i M : Obj β}

theorem has_iff : t.Has (blockObj h y) (t.labelObj b) i M ↔
    t.Valid y b ∧ i = boolObj h (t.source y b) ∧ M = t.inner y b := by
  constructor
  · rintro ⟨_, _, _, _, p⟩
    obtain ⟨q, r, _, s, _⟩ := t.spec_iff.mp p
    exact ⟨q, r, s⟩
  · rintro ⟨q, rfl, rfl⟩
    exact ⟨_, blockObj_cut _ _, _, (t.reports_small y b).2, t.spec q⟩

theorem validSide_iff : t.ValidSide (blockObj h y) (t.labelObj b) i ↔
    t.Valid y b ∧ i = boolObj h (t.source y b) := by
  constructor
  · rintro ⟨_, _, p⟩
    obtain ⟨q, r, _⟩ := t.has_iff.mp p
    exact ⟨q, r⟩
  · rintro ⟨q, rfl⟩
    exact ⟨_, (t.reports_small y b).1, t.has_iff.mpr ⟨q, rfl, rfl⟩⟩

theorem reportAt_eq (q : t.Valid y b) :
    t.reportAt (blockObj h y) (t.labelObj b) (boolObj h (t.source y b)) = t.inner y b :=
  lookup_eq h (t.reports_small y b).1 (t.has_iff.mpr ⟨q, rfl, rfl⟩)
    (fun _ _ p => (t.has_iff.mp p).2.2)

end Labels
end
end OrdinalRecursion.Long
