module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Markers

@[expose] public section

namespace OrdinalRecursion.Short
open Order Ordinal Schedule Addresses Single High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

def Hit (m : Obj β) : Prop := visiting m = zeroObj h ∧ sending m = oneObj h

def Damages (a m : Obj β) : Prop :=
  Hit h m ∧ Mem (left h l (label m)) (left h l a)

def Eligible (n G a b : Obj β) : Prop :=
  b = n ∨ Mem b n ∧ visiting (cell h l G b) = oneObj h ∧ label (cell h l G b) = a ∧
    ¬∃ s, Mem s n ∧ Mem b s ∧ Damages h l a (cell h l G s)

def Born (n G a b : Obj β) := Minimum h l (Eligible h l n G a) b

def Available (n G a b : Obj β) : Prop :=
  ¬∃ s, Mem s n ∧ Mem b s ∧ Hit h (cell h l G s) ∧ label (cell h l G s) = a

def Pending (n G t : Obj β) : Prop :=
  SuccessorGraph t n ∧ visiting (cell h l G t) = oneObj h ∧
  sending (cell h l G t) = oneObj h ∧ High.tripleTail (cell h l G t) = domain h l

def Source (a i : Obj β) : Prop :=
  (left h l (left h l a) = zeroObj h ∧ i = zeroObj h) ∨
  (left h l (left h l a) ≠ zeroObj h ∧ i = oneObj h)

def Opposite (i j : Obj β) : Prop :=
  (i = zeroObj h ∧ j = oneObj h) ∨ (i = oneObj h ∧ j = zeroObj h)

theorem source_iff (a : StrictCofinalityIndex β) (i : Obj β) :
    Source h l (obj h a) i ↔ i = boolObj h (Base.side h (first a)) := by
  unfold Source
  rw [left_at, left_at]
  have v := Schedule.eq_zero h (first (first a))
  by_cases e : first (first a) = start h
  · rw [v.mpr e]; simp [boolObj, Base.side, e]
  · simp [mt v.mp e, boolObj, Base.side, e]

theorem opposite_iff (i : Bool) (j : Obj β) :
    Opposite h (boolObj h i) j ↔ j = boolObj h (!i) := by
  cases i <;> simp [Opposite, boolObj, zero_ne_one h, (zero_ne_one h).symm]

theorem born_exists (n : StrictCofinalityIndex β) (G a : Obj β) : ∃ b, Born h l (obj h n) G a b :=
  minimum_exists h l ⟨n, .inl rfl⟩

theorem pending_iff (n : StrictCofinalityIndex β) (G t : Obj β) :
    Pending h l (obj h n) G t ↔ ∃ u, next h u = n ∧ t = obj h u ∧
      visiting (cell h l G t) = oneObj h ∧ sending (cell h l G t) = oneObj h ∧
      High.tripleTail (cell h l G t) = domain h l := by
  constructor
  · rintro ⟨s, p⟩
    obtain ⟨u, _, rfl⟩ := (Schedule.within h).1 s.1
    exact ⟨u, ((successor_at h u n).1 s).symm, rfl, p⟩
  · rintro ⟨u, rfl, rfl, p⟩
    exact ⟨(successor_at h u _).2 rfl, p⟩

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {n g a b : Γ → Obj β}

/-- Apply the rules of `fm_bound` together with the rules for `cell` and `left`. -/
macro (name := fmCells) "fm_cells" : tactic => `(tactic|
  repeat' (first | with_reducible apply simple_cell | with_reducible apply simple_left | fm_atom))

theorem eligible_test (hn : Term v n) (hg : Term v g) (ha : Term v a) (hb : Term v b) :
    Bounded Mem v (fun w => Eligible h l (n w) (g w) (a w) (b w)) := by
  unfold Eligible Damages Hit sending visiting label
  fm_cells

theorem born_test (hn : Term v n) (hg : Term v g) (ha : Term v a) (hb : Term v b) :
    Bounded Mem v (fun w => Born h l (n w) (g w) (a w) (b w)) :=
  .conj (.mem hb (.param (domain h l))) <| .conj (eligible_test h l hn hg ha hb)
    (.ball hb (eligible_test h l hn.lift hg.lift ha.lift .last).neg)

theorem available_test (hn : Term v n) (hg : Term v g) (ha : Term v a) (hb : Term v b) :
    Bounded Mem v (fun w => Available h l (n w) (g w) (a w) (b w)) := by
  unfold Available Hit sending visiting label
  fm_cells

theorem pending_test (hn : Term v n) (hg : Term v g) (ht : Term v b) :
    Bounded Mem v (fun w => Pending h l (n w) (g w) (b w)) := by
  unfold Pending sending visiting High.tripleTail
  apply (Bounded.successor ht hn).conj
  fm_cells

theorem source_test (ha : Simple v a) (hi : Term v b) :
    Bounded Mem v (fun w => Source h l (a w) (b w)) := by
  unfold Source
  fm_cells

theorem opposite_test (ha : Term v a) (hi : Term v b) :
    Bounded Mem v (fun w => Opposite h (a w) (b w)) := by
  unfold Opposite
  fm_bound

end

end OrdinalRecursion.Short
