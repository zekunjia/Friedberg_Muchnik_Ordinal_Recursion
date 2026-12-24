module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelOrder

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {D E X Y L P Q J R U T : Obj height.{u}} {F : Obj height.{u} → Prop}
  {Γ : Type (u+1)} {v : Scope Γ (Obj height.{u})}
  {d x y p q t : Γ → Obj height}

def bit (s : Bool) (X z : Obj height.{u}) := if s then Mem z X else ¬ Mem z X

theorem bounded_bit (s : Bool) (a : Simple v x) (b : Simple v y) :
    Bounded Mem v (fun w => bit s (x w) (y w)) := by
  cases s
  · exact (b.mem a).neg
  · exact b.mem a

theorem bounded_agree (s : Bool) (e : Simple v d) (a : Simple v x) (b : Simple v y) :
    Bounded Mem v (fun w => Agree (d w) (bit true (x w)) (bit s (y w))) :=
  e.ball (Pairing.bounded_equiv (bounded_bit true a.lift Term.last.simple)
    (bounded_bit s b.lift Term.last.simple))

theorem bounded_earlier (a : Simple v x) (b : Simple v y) :
    Bounded Mem v (fun w => Earlier (x w) (y w)) :=
  ((simple_snd a).mem (simple_snd b)).disj (((simple_snd a).eq (simple_snd b)).conj
    ((simple_fst a).mem (simple_fst b)))

theorem bounded_lex (s : Bool) (e : Simple v d) (a : Simple v x) (b : Simple v y) :
    Bounded Mem v (fun w => Lex (d w) (bit true (x w)) (bit s (y w))) := by
  have z := (Term.last (v := v)).simple
  have u := bounded_earlier Term.last.simple z.lift
  have m := Pairing.bounded_equiv (bounded_bit true a.lift.lift Term.last.simple)
    (bounded_bit s b.lift.lift Term.last.simple)
  exact (bounded_agree s e a b).disj (e.bex ((bounded_bit true a.lift z).neg.conj
    ((bounded_bit s b.lift z).conj (e.lift.ball (u.implies m)))))

noncomputable def word (e : Obj height.{u}) := fst (snd e)
noncomputable def date (e : Obj height.{u}) := snd (snd e)

theorem simple_word (s : Simple v x) : Simple v (fun w => word (x w)) := simple_fst (simple_snd s)

theorem simple_date (s : Simple v x) : Simple v (fun w => date (x w)) := simple_snd (simple_snd s)

/-- An entry is a triple of a row bound, a word, and an exclusive time bound. -/
def ValidList (L P U : Obj height.{u}) :=
  Mem U L ∧ ∀ r, Mem r P → Mem (fst r) L ∧ Mem (date r) time ∧ Included (fst r) U

def Pass (L : Obj height.{u}) (F : Obj height → Prop) (P : Obj height) :=
  (∃ U, ValidList L P U) ∧ ∀ r, Mem r P → ∀ k, Mem k L → Included k (fst r) →
    Lex (productObj k (date r)) (bit true (word r)) (fun z => ¬ F z)

def Forward (L P Q : Obj height.{u}) :=
  (∃ U, ValidList L P U) ∧ ∀ r, Mem r P → ∃ u, Mem u Q ∧ Included (fst r) (fst u) ∧
    Included (date r) (date u) ∧ ∀ k, Mem k L → Included k (fst r) →
      Lex (productObj k (date r)) (bit true (word r)) (bit true (word u))

theorem bounded_valid_list (L : Obj height.{u}) (a : Simple v p) (b : Simple v q) :
    Bounded Mem v (fun w => ValidList L (p w) (q w)) := by
  have z := (Term.last (v := v)).simple
  have l := (Term.param (v := v) L).simple
  exact (b.mem l).conj (a.ball (((simple_fst z).mem l.lift).conj
    (((simple_date z).mem (Term.param time).simple).conj (bounded_included (simple_fst z) b.lift))))

theorem bounded_list (L : Obj height.{u}) (a : Simple v p) :
    Bounded Mem v (fun w => ∃ U, ValidList L (p w) U) := by
  have m := bounded_valid_list L a.lift Term.last.simple
  refine ((Term.param (v := v) L).simple.bex m).congr ?_
  intro w
  exact exists_congr fun U => and_iff_right_of_imp (fun b => b.1)

theorem forward_strict (L : Obj height.{u}) : StrictGraph Mem (Forward L) := by
  have a := (@Term.coord (Obj height.{u}) 2 0).simple
  have b := (@Term.coord (Obj height.{u}) 2 1).simple
  have r := (Term.last (v := coords (α := Obj height.{u}) 2)).simple
  have u := (Term.last (v := Bind (coords (α := Obj height.{u}) 2))).simple
  have k := (Term.last (v := Bind (Bind (coords (α := Obj height.{u}) 2)))).simple
  have d := Long.simple_product k (simple_date r.lift.lift)
  have m := (bounded_included k (simple_fst r.lift.lift)).implies
    (bounded_lex true d (simple_word r.lift.lift) (simple_word u.lift))
  have p := (bounded_included (simple_fst r.lift) (simple_fst u)).conj
    ((bounded_included (simple_date r.lift) (simple_date u)).conj ((Term.param L).simple.ball m))
  exact (SigmaOne.matrix ((bounded_list L a).conj (a.ball (b.lift.bex p)))).strict

def CloseAt (X J T Q : Obj height.{u}) :=
  ∃ u, Mem u Q ∧ Included J (fst u) ∧ Included T (date u) ∧
    Agree (productObj J T) (bit true (word u)) (bit true X)

def Close (X J Q : Obj height.{u}) := ∀ t, Mem t time → CloseAt X J t Q

theorem bounded_close (X J : Obj height.{u}) (a : Simple v t) (b : Simple v q) :
    Bounded Mem v (fun w => CloseAt X J (t w) (q w)) := by
  have u := (Term.last (v := v)).simple
  have j := (Term.param (v := Bind v) J).simple
  have d := Long.simple_product j a.lift
  exact b.bex ((bounded_included j (simple_fst u)).conj
    ((bounded_included a.lift (simple_date u)).conj
      (bounded_agree true d (simple_word u) (Term.param X).simple)))

end OrdinalRecursion.Splitting.Friedman.Levels
