module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Certification

@[expose] public section

namespace OrdinalRecursion.HighOrdinal

universe u

open High (simple_field)

variable {β : Ordinal.{u}} [Balanced β] {p : Predicate β} {hp : Checked p}
  {d : Obj β} {n : CofinalityIndex β}

def Action (p : Predicate β) (t F : Obj β) : Prop :=
  ∃ W, Good p W ∧ ∃ r, Mem r W ∧ High.field 0 r = t ∧ High.field 4 r = F

theorem action_native (hp : Checked p) : Native2 Mem (Action p) := by
  have t := @Term.coord (Obj β) 2
  have a := (t 0).lift.lift.simple
  have b := (t 1).lift.lift.simple
  have W := (Term.last (v := coords (α := Obj β) 2)).simple
  have q := ((simple_field 0 Term.last.simple).eq a).conj ((simple_field 4 Term.last.simple).eq b)
  exact (SigmaOne.matrix ((bounded_good hp W).conj (W.bex q))).ex

theorem action_iff (hp : Checked p) {t F : Obj β} :
    Action p t F ↔ ∃ n, t = number n ∧ F = winners hp n := by
  constructor
  · rintro ⟨W, g, r, m, rfl, rfl⟩
    have h := (pool_iff _ _).2 ⟨_, (g r m).1⟩
    obtain ⟨n, e⟩ := cut_number (pool_spec.domain _ _ h)
    exact ⟨n, e, certified_unique hp n _ _ ⟨e, W, g, m⟩ (chosen_spec hp n)⟩
  · rintro ⟨n, rfl, rfl⟩
    obtain ⟨e, W, g, m⟩ := chosen_spec hp n
    exact ⟨_, g, _, m, e, rfl⟩

theorem action_total (hp : Checked p) : TotalOn (sigmaOneCof β) (Action p) := by
  intro i hi
  obtain ⟨n, rfl⟩ := cut_number hi
  refine ⟨winners hp n, (action_iff hp).2 ⟨n, rfl, rfl⟩, fun F f => ?_⟩
  obtain ⟨m, e, hm⟩ := (action_iff hp).1 f
  rw [number_eq.mp e]
  exact hm

def Output (hp : Checked p) (i : Bool) (x : Obj β) := ∃ n, Entry (run hp n) i x

theorem Fires.output (f : Fires hp n d) (hd : IsTest d) : Output hp (side d) (witness d) :=
  ⟨_, d, f.later (lt_later n), hd, rfl, rfl⟩

theorem output_native (hp : Checked p) (i : Bool) : Native1 Mem (Output hp i) := by
  have x := @Term.coord (Obj β) 1 0
  have t := Term.last (v := coords (α := Obj β) 1)
  have a := (action_native hp).apply t.lift .last
  have b := bounded_entry i Term.last.simple x.lift.lift.simple
  apply (a.conj (.matrix b)).ex.ex.congr
  intro w
  constructor
  · rintro ⟨j, F, h, d, g, e⟩
    obtain ⟨n, _, rfl⟩ := (action_iff hp).1 h
    exact ⟨_, d, Fires.later (hp := hp) g (lt_later n), e⟩
  · rintro ⟨n, d, hd, e⟩
    obtain ⟨m, _, g⟩ := previous hd
    exact ⟨_, _, (action_iff hp).2 ⟨m, rfl, rfl⟩, d, g, e⟩

end OrdinalRecursion.HighOrdinal

end
