module

public import Friedberg_Muchnik_Ordinal_Recursion.ComparisonSupports
public import Friedberg_Muchnik_Ordinal_Recursion.Threshold

namespace OrdinalRecursion.Comparison

@[expose] public section

open Ordinal Order

universe u

variable {β : Ordinal.{u}} {A B : Obj β → Prop}
  {E S : Obj β → Obj β → Prop} {R : Obj β → Obj β → Obj β → Obj β → Obj β → Prop}

def signed (b : Bool) (p : Prop) : Prop := if b then p else ¬p

def Guess (S : Obj β → Obj β → Prop) (m δ W U V : Obj β) : Prop :=
  ∃ F, S m F ∧ Check F δ W U V

def Read (S : Obj β → Obj β → Prop) (b : Bool) (n δ Y x : Obj β) : Prop :=
  ∃ G k, S n G ∧ RowAt G k x ∧ Mem k δ ∧ signed b (Mem k Y)

def Answer (S : Obj β → Obj β → Prop) (R : Obj β → Obj β → Obj β → Obj β → Obj β → Prop)
    (b : Bool) (x U V : Obj β) : Prop :=
  ∃ n δ m W Y, R n δ m W Y ∧ Guess S m δ W U V ∧ Read S b n δ Y x

theorem native_guess (st : Native2 Mem S) : Native5 Mem (Guess S) := by
  have t := @Term.coord (Obj β) 5
  exact ((st.apply (t 0).lift .last).conj
    (.matrix (bounded_check .last (t 1).lift (t 2).lift (t 3).lift (t 4).lift))).ex

theorem native_read (st : Native2 Mem S) (b : Bool) : Native4 Mem (Read S b) := by
  have t := @Term.coord (Obj β) 4
  have G := (Term.last (v := coords (α := Obj β) 4)).lift
  have r := Bounded.rowAt G .last (t 3).lift.lift
  have d := Bounded.mem (R := Mem) (Term.last (v := Bind (coords 4))) (t 1).lift.lift
  have a := Bounded.mem (R := Mem) (Term.last (v := Bind (coords 4))) (t 2).lift.lift
  cases b
  · exact ((st.apply (t 0).lift.lift G).conj (.matrix (r.conj (d.conj a.neg)))).ex.ex
  · exact ((st.apply (t 0).lift.lift G).conj (.matrix (r.conj (d.conj a)))).ex.ex

theorem native_answer (st : Native2 Mem S) (nr : Native5 Mem R) (b : Bool) :
    Native3 Mem (Answer S R b) := by
  let v := coords (α := Obj β) 3
  have t := @Term.coord (Obj β) 3
  have n := (Term.last (v := v)).lift.lift.lift.lift
  have δ := (Term.last (v := Bind v)).lift.lift.lift
  have m := (Term.last (v := Bind (Bind v))).lift.lift
  have W := (Term.last (v := Bind (Bind (Bind v)))).lift
  have r := nr.apply n δ m W .last
  have g := (native_guess st).apply m δ W (t 1).lift.lift.lift.lift.lift
    (t 2).lift.lift.lift.lift.lift
  have a := (native_read st b).apply n δ .last (t 0).lift.lift.lift.lift.lift
  exact (r.conj (g.conj a)).ex.ex.ex.ex.ex

theorem Trace.read {G δ Y k x : Obj β} (t : Trace A G δ Y)
    (single : ∀ k x y, RowAt G k x → RowAt G k y → x = y)
    (r : RowAt G k x) (m : Mem k δ) (b : Bool) : signed b (Mem k Y) ↔ signed b (A x) := by
  have iff : Mem k Y ↔ A x := by
    rw [t k]
    constructor
    · rintro ⟨_, y, s, ay⟩
      rwa [single k x y r s]
    · exact fun ax => ⟨m, x, r, ax⟩
  rw [iff]

theorem weak_of_trace (st : Native2 Mem S) (nr : Native5 Mem R)
    (single : ∀ n G k x y, S n G → RowAt G k x → RowAt G k y → x = y)
    (sound : ∀ n δ m W Y G F, S n G → S m F → R n δ m W Y →
      Trace B F δ W → Trace A G δ Y)
    (cover : ∀ x, ∃ n δ m W Y G F k, S n G ∧ S m F ∧ RowAt G k x ∧ Mem k δ ∧
      Trace B F δ W ∧ R n δ m W Y) : Weak Mem A B := by
  have one (b : Bool) : Test Mem (fun x => signed b (A x)) B := by
    refine ⟨_, native_answer st nr b, ?_⟩
    intro x
    constructor
    · intro a
      obtain ⟨n, δ, m, W, Y, G, F, k, g, f, r, d, t, u⟩ := cover x
      obtain ⟨U, V, z, o⟩ := t.check (fun _ _ _ => single _ _ _ _ _ f)
      have read := (sound n δ m W Y G F g f u t).read
        (fun _ _ _ => single _ _ _ _ _ g) r d b
      exact ⟨U, V, ⟨n, δ, m, W, Y, u, ⟨F, f, z⟩, G, k, g, r, d, read.mpr a⟩, o⟩
    · rintro ⟨U, V, ⟨n, δ, m, W, Y, u, ⟨F, f, z⟩, G, k, g, r, d, a⟩, o⟩
      have t := sound n δ m W Y G F g f u (z.trace o)
      exact (t.read (fun _ _ _ => single _ _ _ _ _ g) r d b).mp a
  exact ⟨one true, one false⟩

theorem weak_of_cofinal (st : Native2 Mem S) (nr : Native5 Mem R)
    (list : ListsLevel (projectum β) E)
    (union : ∀ k x, E k x ↔ ∃ n G, S n G ∧ RowAt G k x)
    (sound : ∀ n δ m W Y G F, S n G → S m F → R n δ m W Y →
      Trace B F δ W → Trace A G δ Y)
    (cofinal : ∀ n G k, S n G → Cut (projectum β) k →
      ∃ δ m W Y F, Mem k δ ∧ S m F ∧ Trace B F δ W ∧ R n δ m W Y) : Weak Mem A B := by
  apply weak_of_trace st nr _ sound
  · intro x
    obtain ⟨k, e⟩ := list.onto x
    obtain ⟨n, G, g, r⟩ := (union k x).mp e
    obtain ⟨δ, m, W, Y, F, d, f, t, u⟩ := cofinal n G k g (list.domain _ _ e)
    exact ⟨n, δ, m, W, Y, G, F, k, g, f, r, d, t, u⟩
  · intro n G k x y g r s
    exact list.single k x y ((union _ _).mpr ⟨n, G, g, r⟩) ((union _ _).mpr ⟨n, G, g, s⟩)

end

end OrdinalRecursion.Comparison
