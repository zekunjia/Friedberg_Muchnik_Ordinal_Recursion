module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Partition
public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Graphs

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}} {A B : Obj β → Prop}

theorem strong_of_native_supports (h : IsSuccLimit β) (n : Native2 Mem (H Mem A)) :
    Strong Mem A B := by
  refine ⟨fun P N _ _ => H Mem A P N, n.apply (.coord 0) (.coord 1), fun P N => ?_⟩
  exact ⟨fun t => ⟨(ops h).empty, (ops h).empty, t, fun x m => ((ops h).empty_spec x m).elim,
    fun x m => ((ops h).empty_spec x m).elim⟩, fun ⟨_, _, t, _⟩ => t⟩

theorem empty_supports (h : IsSuccLimit β) (P N : Obj β) :
    H Mem (fun _ => False) P N ↔ P = (ops h).empty := by
  constructor
  · exact fun t => obj_ext fun x =>
      ⟨fun m => (t.1 x m).elim, fun m => ((ops h).empty_spec x m).elim⟩
  · rintro rfl
    exact ⟨(ops h).empty_spec, fun _ _ f => f⟩

theorem empty_le (h : IsSuccLimit β) : Strong Mem (fun _ => False) A := by
  apply strong_of_native_supports h
  exact (SigmaOne.matrix (Bounded.eq (@Term.coord (Obj β) 2 0) (.param (ops h).empty))).congr
    fun w => (empty_supports h (w 0) (w 1)).symm

theorem strong_empty_iff (h : IsSuccLimit β) :
    Strong Mem A (fun _ => False) ↔ Native2 Mem (H Mem A) := by
  refine ⟨?_, strong_of_native_supports h⟩
  rintro ⟨R, r, ok⟩
  have t := @Term.coord (Obj β) 2
  refine (r.apply (t 0).lift (t 1).lift (.param (ops h).empty) .last).ex.congr ?_
  intro w
  rw [ok]
  constructor
  · exact fun ⟨V, g⟩ => ⟨_, V, g, (empty_supports h _ _).mpr rfl⟩
  · rintro ⟨U, V, g, m⟩
    obtain rfl := (empty_supports h U V).mp m
    exact ⟨V, g⟩

theorem degree_zero_iff (h : IsSuccLimit β) :
    SameDegree A (fun _ => False) ↔ Native2 Mem (H Mem A) :=
  ⟨fun e => (strong_empty_iff h).mp e.1, fun n => ⟨(strong_empty_iff h).mpr n, empty_le h⟩⟩

end OrdinalRecursion.Splitting
