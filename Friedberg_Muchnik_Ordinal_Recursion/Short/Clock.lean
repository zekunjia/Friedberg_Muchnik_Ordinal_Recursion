module

public import Friedberg_Muchnik_Ordinal_Recursion.Definability.Lookup
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Boxes
import Mathlib.Tactic.FinCases

@[expose] public section

namespace OrdinalRecursion.Short
open Order Ordinal Schedule Pairing High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

noncomputable def left (x : Obj β) :=
  lookup h (domain h l) fun a => ∃ b, Mem b (domain h l) ∧ Reads (kappa β) x a b

noncomputable def right (x : Obj β) :=
  lookup h (domain h l) fun b => ∃ a, Mem a (domain h l) ∧ Reads (kappa β) x a b

noncomputable def cell (G t : Obj β) := lookup h (pool h l) fun m => RowAt G t m

noncomputable def clockLabel (n : Obj β) := left h l (left h l (left h l n))

noncomputable def clockQuery (n : Obj β) := right h l (left h l (left h l n))

def MainSlot (n : Obj β) : Prop := left h l n ≠ zeroObj h ∧ right h l n = zeroObj h

include l in
theorem read_factors (t : StrictCofinalityIndex β) :
    Reads (kappa β) (obj h t) (obj h (first t)) (obj h (second t)) :=
  (reads_at h l _ _ _).2 (pair_split t).symm

@[simp] theorem left_at (t : StrictCofinalityIndex β) : left h l (obj h t) = obj h (first t) := by
  apply lookup_eq h (in_dom h l _) ⟨_, in_dom h l _, read_factors h l t⟩
  rintro z _ ⟨_, _, e⟩
  exact (e.determines (read_factors h l t)).1

@[simp] theorem right_at (t : StrictCofinalityIndex β) :
    right h l (obj h t) = obj h (second t) := by
  apply lookup_eq h (in_dom h l _) ⟨_, in_dom h l _, read_factors h l t⟩
  rintro z _ ⟨_, _, e⟩
  exact (e.determines (read_factors h l t)).2

theorem cell_at {G t m : Obj β} (f : Functional G) (a : Mem m (pool h l))
    (g : RowAt G t m) : cell h l G t = m :=
  lookup_eq h a g (fun _ _ p => f _ _ _ p g)

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y z : Γ → Obj β}

include h l in
theorem simple_reads (hx : Simple v x) (hy : Simple v y) (hz : Simple v z) :
    Bounded Mem v (fun w => Reads (kappa β) (x w) (y w) (z w)) := by
  have t := @Term.coord (Obj β) 3
  refine (bounded_reads h (kappa_mCardinal h l).1 (t 0) (t 1) (t 2)).subst_simple
    (f := fun w => ![x w, y w, z w]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

theorem simple_left (hx : Simple v x) :
    Simple v (fun w => left h l (x w)) := by
  have r := simple_reads h l hx.lift.lift (Term.last (v := v)).lift.simple Term.last.simple
  exact Simple.lookup h (Term.param (domain h l)).simple
    ((Term.param (domain h l)).simple.bex r)

theorem simple_right (hx : Simple v x) :
    Simple v (fun w => right h l (x w)) := by
  have r := simple_reads h l hx.lift.lift Term.last.simple (Term.last (v := v)).lift.simple
  exact Simple.lookup h (Term.param (domain h l)).simple
    ((Term.param (domain h l)).simple.bex r)

theorem simple_cell (hg : Simple v x) (ht : Simple v y) :
    Simple v (fun w => cell h l (x w) (y w)) :=
  Simple.lookup h (Term.param (pool h l)).simple (simple_row hg.lift ht.lift Term.last.simple)

theorem main_test (hx : Simple v x) : Bounded Mem v (fun w => MainSlot h l (x w)) :=
  (simple_ne (simple_left h l hx) (Term.param (zeroObj h)).simple).conj
    ((simple_right h l hx).eq (Term.param (zeroObj h)).simple)

end

noncomputable abbrev who (n : StrictCofinalityIndex β) := first (first (first n))
noncomputable abbrev query (n : StrictCofinalityIndex β) := second (first (first n))

@[simp] theorem who_at (n : StrictCofinalityIndex β) :
    clockLabel h l (obj h n) = obj h (who n) := by
  simp only [clockLabel, who, left_at]

@[simp] theorem query_at (n : StrictCofinalityIndex β) :
    clockQuery h l (obj h n) = obj h (query n) := by
  simp only [clockQuery, query, left_at, right_at]

theorem slot_iff (a q n m : StrictCofinalityIndex β) :
    (stageClock h l).Slots ((stageClock h l).pair a q) n m ↔
    MainSlot h l (obj h n) ∧ who n = a ∧ query n = q ∧ next h n = m := by
  constructor
  · intro s
    have p := s.consecutive (clock_laws _ _)
    have nm := le_antisymm ((next_le h _ _).2 p.1) (p.2 _ (next_gt h n))
    obtain ⟨u, v, rfl, _⟩ := s
    refine ⟨?_, ?_, ?_, nm⟩
    · simp only [MainSlot, left_at, right_at, stageClock, first_pair, second_pair, ne_eq, eq_zero]
      exact ⟨v.ne', rfl⟩
    · simp only [who, stageClock, first_pair]
    · simp only [query, stageClock, first_pair, second_pair]
  · rintro ⟨p, rfl, rfl, rfl⟩
    simp only [MainSlot, left_at, right_at, ne_eq, eq_zero] at p
    have v : (stageClock h l).zero < first n :=
      lt_of_le_of_ne (show (0 : Ordinal.{u}) ≤ (first n).val from zero_le) (Ne.symm p.1)
    have u : (stageClock h l).pair ((stageClock h l).pair (who n) (query n))
        (second (first n)) = first n := by
      simp only [stageClock, who, query, pair_split]
    have e : n = (stageClock h l).pair (first n) (stageClock h l).zero := by
      rw [show (stageClock h l).zero = second n from p.2.symm, stageClock, pair_split]
    refine ⟨second (first n), ?_⟩
    rw [u]
    have a := (clock_laws (kappa_limit h) (kappa_closed h l)).next _ v
    rw [← e] at a
    exact ⟨v, e, le_antisymm ((next_le h _ _).2 a.1) (a.2 _ (next_gt h n))⟩

end OrdinalRecursion.Short
