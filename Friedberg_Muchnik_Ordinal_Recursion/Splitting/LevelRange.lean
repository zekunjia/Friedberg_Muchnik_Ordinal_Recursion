module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelTruth

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {L U Z T B W x : Obj height.{u}} {E : Obj height.{u} → Obj height → Prop}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj height.{u})} {a b d e : Γ → Obj height}

def LocalCell (L U T Z x : Obj height.{u}) :=
  ∀ r, Mem r U → ∃ P, Mem P (words (block U)) ∧ Mem x P ∧
    ∃ Q, Mem Q (queries U) ∧ ∃ z, Mem z U ∧ RowAt T (pair P Q) z ∧
      ListDomain L Q ∧ ∀ j, Mem j Q → Mem r (fst j) ∧
        Lex (block (fst j)) (bit true (snd j)) (bit true Z)

theorem bounded_local_cell (L : Obj height.{u}) (u : Simple v a) (t : Simple v b)
    (z : Simple v d) (m : Simple v e) :
    Bounded Mem v (fun w => LocalCell L (a w) (b w) (d w) (e w)) := by
  have r := (Term.last (v := v)).simple
  have p := (Term.last (v := Bind v)).simple
  have q := (Term.last (v := Bind (Bind v))).simple
  have i := (Term.last (v := Bind (Bind (Bind (Bind v))))).simple
  have l := (r.lift.lift.lift.lift.mem (simple_fst i)).conj (bounded_lex true
    (simple_block (simple_fst i)) (simple_snd i) z.lift.lift.lift.lift.lift)
  have y := (simple_pair (simple_pair p.lift.lift q.lift) Term.last.simple).mem t.lift.lift.lift.lift
  have n := (simple_queries u.lift.lift).bex (u.lift.lift.lift.bex (y.conj
    ((bounded_domain L q.lift).conj (q.lift.ball l))))
  exact u.ball ((simple_words (simple_block u.lift)).bex ((m.lift.lift.mem p).conj n))

noncomputable def localImage (L U T Z : Obj height.{u}) :=
  Long.select limit (block U) (LocalCell L U T Z)

theorem mem_image : Mem x (localImage L U T Z) ↔ Mem x (block U) ∧ LocalCell L U T Z x :=
  Long.mem_select limit _ (bounded_local_cell L (Term.param _).simple (Term.param _).simple
    (Term.param _).simple (Term.coord 0).simple)

theorem simple_image (L : Obj height.{u}) (u : Simple v a) (t : Simple v b) (z : Simple v d) :
    Simple v (fun w => localImage L (a w) (b w) (d w)) :=
  Long.simple_select limit (P := fun w => LocalCell L (a w) (b w) (d w))
    (simple_block u) (bounded_local_cell L u.lift t.lift z.lift Term.last.simple)

noncomputable def localRange (L U T : Obj height.{u}) :=
  Long.select limit (words (block U))
    (fun Y => ∃ Z, Mem Z (words (block U)) ∧ Y = localImage L U T Z)

theorem simple_range (L : Obj height.{u}) (u : Simple v a) (t : Simple v b) :
    Simple v (fun w => localRange L (a w) (b w)) := by
  have p := simple_words (simple_block u)
  exact Long.simple_select limit (P := fun w Y => ∃ Z, Mem Z (words (block (a w))) ∧
    Y = localImage L (a w) (b w) Z) p (p.lift.bex (Term.last.lift.simple.eq
      (simple_image L u.lift.lift t.lift.lift Term.last.simple)))

theorem mem_range (c : Cut alpha U) : Mem W (localRange L U T) ↔
    ∃ Z, Mem Z (words (block U)) ∧ W = localImage L U T Z := by
  have p := (Term.param (words (block U))).simple (v := coords (α := Obj height.{u}) 1)
  have e := Long.mem_select limit (words (block U)) (x := W)
    (P := fun Y => ∃ Z, Mem Z (words (block U)) ∧ Y = localImage L U T Z)
    (p.bex ((Term.coord 0).lift.simple.eq (simple_image L (Term.param U).simple
      (Term.param T).simple Term.last.simple)))
  refine e.trans (and_iff_right_of_imp ?_)
  rintro ⟨Z, _, rfl⟩
  exact (mem_words_iff (block_small c)).2 fun _ m => (mem_image.mp m).1

def Range (L : Obj height.{u}) (E : Obj height → Obj height → Prop) (U B : Obj height) :=
  ∃ T, Table E U T ∧ B = localRange L U T

theorem range_strict (L : Obj height.{u}) (e : Native2 Mem E) : StrictGraph Mem (Range L E) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have u := (@Term.coord (Obj height.{u}) 2 0).lift
  have b := (@Term.coord (Obj height.{u}) 2 1).lift
  have a := b.simple.eq (simple_range L u.simple Term.last.simple)
  exact (((table_strict e).apply u .last).conj (SigmaOne.matrix a).strict).ex

theorem range_unique (L : Obj height.{u}) (E : Obj height → Obj height → Prop) :
    ∀ U B C, Cut alpha U → Range L E U B → Range L E U C → B = C := by
  rintro U _ _ _ ⟨T, t, rfl⟩ ⟨S, s, rfl⟩
  rw [t.2.unique s.2]

end OrdinalRecursion.Splitting.Friedman.Levels
