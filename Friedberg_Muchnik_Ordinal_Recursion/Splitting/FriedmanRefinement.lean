module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanFactor
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanBound
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanWeak

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {T G : Obj height.{u}} {F D A B : Obj height.{u} → Prop}
  {R : Obj height.{u} → Obj height → Prop} {X : Bool → Obj height.{u} → Prop}

def RowOffer (T G : Obj height.{u}) (R : Obj height → Obj height → Prop)
    (P Z : Obj height.{u}) :=
  ∃ P' Y U V i j, Included P P' ∧ R P' Y ∧ Y = Eval.pair U V ∧ Mem U T ∧ Mem V T ∧
    Mem i rows ∧ Mem j rows ∧ RowAt G U i ∧ RowAt G V j ∧
      Z = Eval.pair (wholeRow i) (wholeRow j)

theorem rowOffer_strict (r : StrictGraph Mem R) : StrictGraph Mem (RowOffer T G R) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  let q := coords (α := Obj height.{u}) 2
  have c (k : Fin 2) := (@Term.coord (Obj height.{u}) 2 k).lift.lift.lift.lift.lift.lift
  have P := (Term.last (v := q)).lift.lift.lift.lift.lift
  have Y := (Term.last (v := Bind q)).lift.lift.lift.lift
  have U := (Term.last (v := Bind (Bind q))).lift.lift.lift
  have V := (Term.last (v := Bind (Bind (Bind q)))).lift.lift
  have i := (Term.last (v := Bind (Bind (Bind (Bind q))))).lift
  have j := Term.last (v := Bind (Bind (Bind (Bind (Bind q)))))
  have l := Eval.simple_binary tagCode i.simple (Term.param time).simple
  have b := Eval.simple_binary tagCode j.simple (Term.param time).simple
  have out := (c 1).simple.eq (Eval.simple_pair l b)
  have t := (Bounded.rowAt (.param G) U i).conj ((Bounded.rowAt (.param G) V j).conj out)
  have d := (Bounded.mem i (.param rows)).conj ((Bounded.mem j (.param rows)).conj t)
  have s := (Bounded.mem U (.param T)).conj ((Bounded.mem V (.param T)).conj d)
  have y := (Y.simple.eq (U.simple_pair V)).conj s
  exact ((SigmaOne.matrix (bounded_included (c 0).simple P.simple)).strict.conj
    ((r.apply P Y).conj (SigmaOne.matrix y).strict)).ex.ex.ex.ex.ex.ex

theorem refine_offers (f : Matrix F) (n : Native1 Mem A) (m : Native1 Mem B)
    (o : Offers (Success F) (Together (positive A) (positive B))) :
    ∃ Y Z, Matrix Y ∧ Matrix Z ∧ Offers (Success Y) (positive A) ∧
      Offers (Success Z) (positive B) ∧
      Offers (Success F) (Together (Success Y) (Success Z)) := by
  obtain ⟨R, r, t⟩ := o
  obtain ⟨T, tr, b⟩ := joint_bound f n m r t
  obtain ⟨G, g⟩ := injection T
  refine ⟨_, _, factor_matrix g n, factor_matrix g m, factor_offers T G A, factor_offers T G B,
    RowOffer T G R, rowOffer_strict r, fun P => ?_⟩
  constructor
  · intro ok
    obtain ⟨P', U, V, sub, e, mu, mv, a, c⟩ := b P ok
    obtain ⟨i, mi, u⟩ := g.1 U mu
    obtain ⟨j, mj, v⟩ := g.1 V mv
    exact ⟨_, ⟨P', _, U, V, i, j, sub, e, rfl, mu, mv, mi, mj, u, v, rfl⟩,
      together_pair.mpr ⟨(row_iff tr g mu mi u).mpr a, (row_iff tr g mv mj v).mpr c⟩⟩
  · rintro ⟨_, ⟨P', _, U, V, i, j, sub, e, rfl, mu, mv, mi, mj, u, v, rfl⟩, ok⟩
    obtain ⟨a, c⟩ := together_pair.mp ok
    exact ((t _).mpr ⟨_, e, together_pair.mpr
      ⟨(row_iff tr g mu mi u).mp a, (row_iff tr g mv mj v).mp c⟩⟩).subset sub

structure Refinement (F : Obj height.{u} → Prop) (Y : Bool → Obj height → Prop) : Prop where
  matrix : ∀ i, Matrix (Y i)
  below : ∀ i, Offers (Success (Y i)) (Success F)
  strict : ∀ i, ¬ Offers (Success F) (Success (Y i))
  joint : Offers (Success F) (Together (Success (Y false)) (Success (Y true)))

/-- A nontrivial splitting of the represented degree induces a refinement
by two matrices whose success predicates reduce to the positive questions
for the corresponding factors. -/
theorem refine_split (f : Matrix F) (p : Realizes F A) (n : Native1 Mem D)
    (m : Native1 Mem (fun x => ¬ D x)) (w : Weak Mem (diagonal limit) D)
    (s : NontrivialDegreeSplitting limit (join limit D A) X) :
    ∃ Y, Refinement F Y ∧ ∀ i, Offers (Success (Y i)) (positive (X i)) := by
  have a := join_native limit (s.1 false) (s.1 true)
  have b := (offers_iff limit n m w p.1 a).mpr (s.2.2.1.trans (le_join_right limit))
  have q := p.2.1.trans limit (b.trans limit
    (positive_join_equivalent limit (X false) (X true)).1)
  obtain ⟨U, V, u, v, r, t, o⟩ := refine_offers f (s.1 false) (s.1 true) q
  let Y := fun i : Bool => if i then V else U
  have l (i : Bool) : Offers (Success (Y i)) (positive (X i)) := by
    cases i
    · exact r
    · exact t
  refine ⟨Y, ⟨?_, ?_, ?_, o⟩, l⟩
  · intro i
    cases i
    · exact u
    · exact v
  · intro i
    have c := (join_le_iff limit).mpr ⟨le_join_left limit, (s.2.1 i).1⟩
    exact (l i).trans limit (((offers_iff limit n m w (s.1 i) p.1).mpr c).trans limit p.2.2)
  · intro i e
    have c := (offers_iff limit n m w p.1 (s.1 i)).mp (p.2.2.trans limit (e.trans limit (l i)))
    exact (s.2.1 i).2 (c.trans
      ((join_le_iff limit).mpr ⟨(split_above s n m i).1, Strong.refl _ _⟩))

end
end OrdinalRecursion.Splitting.Friedman
