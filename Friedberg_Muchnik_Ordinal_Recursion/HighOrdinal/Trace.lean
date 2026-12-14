module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Update

@[expose] public section

namespace OrdinalRecursion.HighOrdinal

universe u

open High (field simple_field simple_matrix fst_pair snd_pair)
open Eval (pair)

variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {p : Predicate β}
  {W U r t X d : Γ → Obj β}

local notation "rowStage" => High.field 0
local notation "rowPool" => High.field 1
local notation "rowPast" => High.field 3
local notation "rowWinners" => High.field 4

def Prior (W t d : Obj β) : Prop :=
  ∃ r, Mem r W ∧ Mem (rowStage r) t ∧ Mem d (rowWinners r)

def Past (W t X : Obj β) : Prop :=
  (∀ d, Mem d X → Prior W t d) ∧
    ∀ i, Mem i t → ∃ r, Mem r W ∧ rowStage r = i ∧ ∀ d, Mem d (rowWinners r) → Mem d X

theorem bounded_prior (a : Simple v W) (b : Simple v t) (c : Simple v d) :
    Bounded Mem v (fun w => Prior (W w) (t w) (d w)) :=
  a.bex (((simple_field 0 Term.last.simple).mem b.lift).conj
    (c.lift.mem (simple_field 4 Term.last.simple)))

theorem bounded_past (a : Simple v W) (b : Simple v t) (c : Simple v X) :
    Bounded Mem v (fun w => Past (W w) (t w) (X w)) := by
  have i := Term.last (v := v)
  have s := Term.last (v := Bind v)
  exact (c.ball (bounded_prior a.lift b.lift i.simple)).conj
    (b.ball (a.lift.bex (((simple_field 0 s.simple).eq i.lift.simple).conj
      ((simple_field 4 s.simple).ball (c.lift.lift.lift.mem_term .last)))))

theorem Past.grow {W U t X : Obj β} (h : Past W t X) (m : Eval.Extends W U) :
    Past U t X := by
  constructor
  · intro d hd
    obtain ⟨r, hr, g⟩ := h.1 d hd
    exact ⟨r, m _ hr, g⟩
  · intro i hi
    obtain ⟨r, hr, g⟩ := h.2 i hi
    exact ⟨r, m _ hr, g⟩

variable [Balanced β]

/-- A trace row stores its stage, available pool and pool certificate in slots 0–2.
Slot 3 collects the earlier winners and slot 4 records the winners at this stage. -/
def Row (p : Predicate β) (W r : Obj β) : Prop :=
  PoolCheck (rowStage r) (rowPool r) (High.field 2 r) ∧ Past W (rowStage r) (rowPast r) ∧
    Update p (rowPool r) (rowPast r) (rowWinners r)

def Good (p : Predicate β) (W : Obj β) : Prop := ∀ r, Mem r W → Row p W r

def Covers (p : Predicate β) (t W : Obj β) : Prop :=
  Good p W ∧ ∃ r, Mem r W ∧ rowStage r = t

theorem bounded_row (hp : Checked p) (a : Simple v W) (b : Simple v r) :
    Bounded Mem v (fun w => Row p (W w) (r w)) :=
  (simple_matrix pool_bounded (simple_field 0 b) (simple_field 1 b) (simple_field 2 b)).conj
    ((bounded_past a (simple_field 0 b) (simple_field 3 b)).conj
      (bounded_update hp (simple_field 1 b) (simple_field 3 b) (simple_field 4 b)))

theorem bounded_good (hp : Checked p) (a : Simple v W) :
    Bounded Mem v (fun w => Good p (W w)) := a.ball (bounded_row hp a.lift Term.last.simple)

theorem covers_native (hp : Checked p) : Native2 Mem (Covers p) := by
  have t := @Term.coord (Obj β) 2
  exact .matrix ((bounded_good hp (t 1).simple).conj
    ((t 1).simple.bex ((simple_field 0 Term.last.simple).eq (t 0).lift.simple)))

variable {W U r : Obj β}

theorem Row.grow (h : Row p W r) (m : Eval.Extends W U) : Row p U r :=
  ⟨h.1, h.2.1.grow m, h.2.2⟩

end OrdinalRecursion.HighOrdinal

end
