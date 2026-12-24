module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalComputability
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalRecursion

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical

open Ordinal Order Eval Pairing
open scoped Computability

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) {Y : Obj β → Prop}
  {A B R : ℕ → Prop}

def Query (Y : Obj β → Prop) (A : ℕ → Prop) : Prop :=
  ∃ F, Native3 Mem F ∧ ∀ n, A n ↔ ∃ U V, F (tag h n) U V ∧ H Mem Y U V

theorem Query.of_native (n : Native1 Mem (Numbers h A)) : Query h Y A := by
  refine ⟨fun x _ _ => Numbers h A x, n.apply (.coord 0), fun i => ?_⟩
  exact ⟨fun a => ⟨(ops h).empty, (ops h).empty, (numbers_tag h).mpr a,
    fun x m => ((ops h).empty_spec x m).elim, fun x m => ((ops h).empty_spec x m).elim⟩,
    fun ⟨_, _, p, _⟩ => (numbers_tag h).mp p⟩

theorem Query.to_native (q : Query h (fun _ => False) A) :
    Native1 Mem (Numbers h A) := by
  obtain ⟨F, n, e⟩ := q
  have empty : Internal (β := β) (fun _ => False) :=
    ⟨(ops h).empty, fun x => iff_of_false id ((ops h).empty_spec x)⟩
  apply numbers_native h (F := fun x => ∃ U V, F x U V ∧ H Mem (fun _ => False) U V) _ e
  have x := (@Term.coord (Obj β) 1 0).lift.lift
  have u := (Term.last (v := coords (α := Obj β) 1)).lift
  exact ((n.apply x u .last).conj (.matrix (internal_compatibility empty u .last))).ex.ex

def Retain (E : ObjRel3 β) (x U V : Obj β) :=
  ∃ P N, E x P N ∧ Included P U ∧ Included N V

theorem retain_native {F : ObjRel3 β} (f : Native3 Mem F) : Native3 Mem (Retain F) := by
  have c (i : Fin 3) := (@Term.coord (Obj β) 3 i).lift.lift
  have P := (Term.last (v := coords (α := Obj β) 3)).lift
  exact ((f.apply (c 0) P .last).conj (.matrix
    ((bounded_included P.simple (c 1).simple).conj
      (bounded_included Term.last.simple (c 2).simple)))).ex.ex

theorem retain_sound {F : ObjRel3 β} {x U V : Obj β} (r : H Mem Y U V) (p : Retain F x U V) :
    ∃ P N, F x P N ∧ H Mem Y P N := by
  obtain ⟨P, N, e, g, k⟩ := p
  exact ⟨P, N, e, fun z b => r.1 z (g z b), fun z b => r.2 z (k z b)⟩

theorem retain_complete {F : ObjRel3 β} {x : Obj β} (p : ∃ P N, F x P N ∧ H Mem Y P N) :
    Eventually unrestricted Y (Retain F x) := by
  obtain ⟨P, N, e, r⟩ := p
  exact ⟨P, N, trivial, trivial, r, fun _ _ g k => ⟨P, N, e, g, k⟩⟩

theorem simulate_oracle (a : Query h Y A) (b : Query h Y (fun i => ¬ A i)) :
    Simulates h unrestricted Y (oracle A) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨P, p, yes⟩ := a
  obtain ⟨N, n, no⟩ := b
  refine ⟨fun x z U V => (z = tag h 0 ∧ Retain P x U V) ∨ (z = tag h 1 ∧ Retain N x U V),
    ?_, ?_, ?_⟩
  · have c := @Term.coord (Obj β) 4
    exact ((SigmaOne.matrix (Bounded.eq (R := Mem) (c 1) (.param (tag h 0)))).conj
      ((retain_native p).apply (c 0) (c 2) (c 3))).disj
      ((SigmaOne.matrix (Bounded.eq (c 1) (.param (tag h 1)))).conj
        ((retain_native n).apply (c 0) (c 2) (c 3)))
  · rintro i o U V m (⟨e, k⟩ | ⟨e, k⟩)
    · exact Part.mem_some_iff.mpr (((tag_eq h).mp e).trans
        (bit_zero.mpr ((yes i).mpr (retain_sound m k))).symm)
    · exact Part.mem_some_iff.mpr (((tag_eq h).mp e).trans
        (bit_one.mpr ((no i).mpr (retain_sound m k))).symm)
  · intro i o r
    obtain rfl : o = bit A i := Part.mem_some_iff.mp r
    by_cases m : A i
    · exact (retain_complete ((yes i).mp m)).imp fun _ _ g =>
        .inl ⟨(tag_eq h).mpr (bit_zero.mpr m), g⟩
    · exact (retain_complete ((no i).mp m)).imp fun _ _ g =>
        .inr ⟨(tag_eq h).mpr (bit_one.mpr m), g⟩

theorem Query.of_ce (u : Simulates h unrestricted Y (oracle R)) (p : CE R A) : Query h Y A := by
  obtain ⟨f, c, e⟩ := p
  obtain ⟨F, n, s, t⟩ := Simulates.recursiveIn h (fun g (a : g ∈ ({oracle R} : Set (ℕ →. ℕ))) =>
    (Set.mem_singleton_iff.mp a).symm ▸ u) c
  refine ⟨fun i U V => ∃ z, Cut ω z ∧ F i z U V, ?_, fun i => ?_⟩
  · have d (k : Fin 3) := (@Term.coord (Obj β) 3 k).lift
    exact ((SigmaOne.matrix (Bounded.cut h (omega0_le_of_isSuccLimit h) .last)).conj
      (n.apply (d 0) .last (d 1) (d 2))).ex
  · rw [e, Part.dom_iff_mem]
    constructor
    · rintro ⟨o, r⟩
      obtain ⟨U, V, b, a⟩ := (t _ _ r).get
      exact ⟨U, V, ⟨_, cut_tag h _, a⟩, b⟩
    · rintro ⟨U, V, ⟨z, c, a⟩, b⟩
      obtain ⟨o, rfl⟩ := (number_iff h).mp c
      exact ⟨o, s i o U V b a⟩

theorem Oracle.native_iff (r : Oracle h R) : Native1 Mem (Numbers h A) ↔ CE R A := by
  constructor
  · intro n
    obtain ⟨e, g⟩ := r.universal A n
    apply Semi.ce
    refine ⟨_, (Total.call ((Total.const e).pair Total.id)), fun i => ?_⟩
    rw [g]
    exact exists_congr fun _ => bit_zero.symm
  · intro c
    exact Query.to_native h (Query.of_ce h
      (simulate_oracle h (Query.of_native h r.yes) (Query.of_native h r.no)) c)

theorem Oracle.indices_iff (r : Oracle h R) (e : Enumeration h) :
    Native1 Mem Y ↔ CE R (fun n => Y (e.E n)) := by
  rw [← r.native_iff h]
  constructor
  · intro y
    apply ((e.graph.apply (Term.coord 0).lift .last).conj (y.apply .last)).ex.congr
    intro w
    exact ⟨fun ⟨_, ⟨i, b, rfl⟩, m⟩ => ⟨i, b, m⟩, fun ⟨i, b, m⟩ => ⟨_, ⟨i, b, rfl⟩, m⟩⟩
  · intro n
    apply ((e.graph.apply .last (Term.coord 0).lift).conj (n.apply .last)).ex.congr
    intro w
    constructor
    · rintro ⟨_, ⟨i, rfl, f⟩, g⟩
      exact (congrArg Y f).mp ((numbers_tag h (A := fun n => Y (e.E n))).mp g)
    · intro m
      let i := e.E.symm (w 0)
      have b : e.E i = w 0 := e.E.apply_symm_apply _
      exact ⟨_, ⟨i, rfl, b⟩, i, rfl, (congrArg Y b).mpr m⟩

end OrdinalRecursion.Splitting.Numerical
