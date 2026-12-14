module

public import Friedberg_Muchnik_Ordinal_Recursion.EqualCase.Pull
public import Friedberg_Muchnik_Ordinal_Recursion.EqualCase.Split
public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Solution

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order High

universe u
variable {β : Ordinal.{u}}

namespace EqualCase

variable {E F : Obj β → Obj β → Prop} {A B X : Obj β → Prop}

theorem encode_strong (h : IsSuccLimit β) (eq : sigmaOneCof β = projectum β)
    (p : Placement F) (e : Presentation E) : Strong Mem (Encode E F A) A := by
  refine ⟨_, pull_native h p e, fun _ _ => ⟨pull_exists h eq p e, ?_⟩⟩
  rintro ⟨_, _, a, b⟩
  exact a.sound h eq p e b

theorem test_strong (t : Test Mem X A) (s : Strong Mem A B) : Test Mem X B := by
  obtain ⟨T, n, g⟩ := t
  obtain ⟨S, m, f⟩ := s
  refine ⟨fun x U V => ∃ P N, T x P N ∧ S P N U V, ?_, ?_⟩
  · have a := @Term.coord (Obj β) 3
    have P := (Term.last (v := coords (α := Obj β) 3)).lift
    exact ((n.apply (a 0).lift.lift P .last).conj
      (m.apply P .last (a 1).lift.lift (a 2).lift.lift)).ex.ex
  · intro x
    rw [g]
    constructor
    · rintro ⟨P, N, v, a⟩
      obtain ⟨U, V, w, b⟩ := (f P N).mp a
      exact ⟨U, V, ⟨P, N, v, w⟩, b⟩
    · rintro ⟨U, V, ⟨P, N, v, w⟩, b⟩
      exact ⟨P, N, v, (f P N).mpr ⟨U, V, w, b⟩⟩

theorem negative_of_code (p : Placement F) (e : Presentation E)
    (t : Test Mem (fun x => ¬ Encode E F A x) B) : Test Mem (fun x => ¬ A x) B := by
  obtain ⟨T, n, g⟩ := t
  refine ⟨fun x U V => ∃ i r z, E i x ∧ F i r ∧ snd r = z ∧ T z U V, ?_, ?_⟩
  · have a := @Term.coord (Obj β) 3
    have i := (Term.last (v := coords (α := Obj β) 3)).lift.lift
    have r := (Term.last (v := Bind (coords (α := Obj β) 3))).lift
    have c := (simple_snd r.simple).eq Term.last.simple
    have b := n.apply .last (a 1).lift.lift.lift (a 2).lift.lift.lift
    exact ((e.native.apply i (a 0).lift.lift.lift).conj
      ((p.native.apply i r).conj ((SigmaOne.matrix c).conj b))).ex.ex.ex
  · intro x
    constructor
    · intro ax
      obtain ⟨i, k⟩ := e.list.onto x
      obtain ⟨r, w, _⟩ := p.total i (e.list.domain _ _ k)
      obtain ⟨U, V, v, b⟩ := (g _).mp ((p.code_iff e w k).not.mpr ax)
      exact ⟨U, V, ⟨i, r, _, k, w, rfl, v⟩, b⟩
    · rintro ⟨U, V, ⟨i, r, _, k, w, rfl, v⟩, b⟩
      exact (p.code_iff e w k).not.mp ((g _).mpr ⟨U, V, v, b⟩)

end EqualCase

open EqualCase

theorem no_negative_tests_equal (h : IsSuccLimit β) (eq : sigmaOneCof β = projectum β) :
    ∃ A : Bool → Obj β → Prop, (∀ i, Native1 Mem (A i)) ∧
      (∀ i x, A i x → Cut (projectum β) x) ∧
      ∀ i, ¬ Test Mem (fun x => ¬ A i x) (A (!i)) := by
  obtain ⟨B, n, no⟩ := no_negative_tests_high h eq.ge
  obtain ⟨E, e⟩ := presentation h eq.le
  obtain ⟨F, p⟩ := placement_exists h eq e
  refine ⟨fun i => Encode E F (B i), fun i => p.native_encode h e (n i), fun _ _ => p.cut, ?_⟩
  intro i t
  exact no i (negative_of_code p e (test_strong t (encode_strong h eq p e)))

end

end OrdinalRecursion
