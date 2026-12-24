module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelPressing
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelOffers

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {Γ : Type (u+1)} {v : Scope Γ (Obj height.{u})}
  {g b u y p : Γ → Obj height.{u}} {K U X Y V B T Z P r : Obj height.{u}}
  {F : Obj height.{u} → Prop} {G : Obj height.{u} → Obj height → Prop}

def Read (K X U b Z B P : Obj height.{u}) :=
  ∀ V, Mem V B → Coincide (block K) V X →
    Agree (productObj U b) (bit true V) (bit false Z) → Included P V

theorem bounded_read (K X : Obj height.{u}) (a : Term v u) (d : Term v b)
    (e : Term v y) (h : Term v g) (s : Term v p) :
    Bounded Mem v (fun w => Read K X (u w) (b w) (y w) (g w) (p w)) := by
  have m := bounded_agree true (Term.param (block K)).simple
    (Term.last (v := v)).simple (Term.param X).simple
  have n := bounded_agree false (Long.simple_product a.lift.simple d.lift.simple)
    Term.last.simple e.lift.simple
  exact .ball h (m.implies (n.implies (bounded_included s.lift.simple Term.last.simple)))

theorem Read.correct (k : Included K U) (w : Exact (fun z => ¬ F z) (block K) X)
    (x : Exact (fun z => ¬ F z) (block U) Y) (m : Mem Y B)
    (r : Rectangle F U T Z) (s : Restore U B Y K T) : Read K X U T Z B P ↔ Included P Y := by
  have l : Coincide (block K) Y X := fun z a =>
    (maximum_agree x (block_incl k) z a).trans (maximum_agree w (fun _ h => h) z a).symm
  have h : Agree (productObj U T) (bit true Y) (bit false Z) :=
    fun z a => (maximum_agree x (incl_prod (fun _ b => b) (time_inclusion r.2.1)) z a).trans
      (rectangle_agree r (fun _ v => v) z a).symm
  exact ⟨fun t => t Y m l h, fun p V y d e => included_trans p
    (s V y (fun z a => (d z a).trans (l z a).symm) (fun z a => (e z a).trans (h z a).symm))⟩

def Recovers (F : Obj height.{u} → Prop) (G : Obj height → Obj height → Prop)
    (K X T P : Obj height) :=
  ∃ i b U B Z, RowAt T i b ∧ Graph omegaOne alephL i U ∧ G U B ∧
    Rectangle F U b Z ∧ Read K X U b Z B P

theorem recovery_strict (f : Matrix F) (n : StrictGraph Mem G) (K X T : Obj height.{u}) :
    StrictPredicate Mem (Recovers F G K X T) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  let c := coords (α := Obj height.{u}) 1
  have t := (@Term.coord (Obj height.{u}) 1 0).lift.lift.lift.lift.lift
  have i := (Term.last (v := c)).lift.lift.lift.lift
  have b := (Term.last (v := Bind c)).lift.lift.lift
  have u := (Term.last (v := Bind (Bind c))).lift.lift
  have g := (Term.last (v := Bind (Bind (Bind c)))).lift
  have a := (SigmaOne.matrix (Bounded.rowAt (.param T) i b)).strict
  have e := (SigmaOne.matrix ((enumeration limit proper).bounded i u)).strict
  have h := (f.strict u b .last).conj (SigmaOne.matrix (bounded_read K X u b .last g t)).strict
  exact (a.conj (e.conj ((n.apply u g).conj h))).ex.ex.ex.ex.ex

theorem strict_of_chains (f : Matrix F) (n : StrictGraph Mem G)
    (one : ∀ U B C, Cut alpha U → G U B → G U C → B = C) (s : StationaryChains F G) :
    StrictPredicate Mem (Success F) := by
  obtain ⟨r, h, a⟩ := press f n s
  obtain ⟨T, t⟩ := good_record f n r
  obtain ⟨j, hj, rfl⟩ := (cut_iff limit (one_lt_alpha.trans proper).le _).mp h
  obtain ⟨X, x⟩ := f.maximum (segment_cut hj)
  refine (recovery_strict f n (segment hj) X T).congr ?_
  intro w
  constructor
  · rintro ⟨i, b, U, B, Z, e, g, v, p, d⟩
    obtain ⟨_, _, _, K, N, C, Y, y, z, k, q, m, l, u⟩ := (t _ _).1 e
    obtain rfl := y.right_unique (idx_graph hj)
    obtain rfl := z.right_unique g
    obtain rfl := one _ _ _ p.1 v q
    exact (success_of_exact p.1 l).subset ((Read.correct k x l m p u).1 d)
  · intro y
    obtain ⟨k, hk, m⟩ := y.1.bound
    obtain ⟨i, d, b, u, o⟩ := a (idx hk) ((cut_point limit _).2 hk)
    obtain ⟨v, K, U, B, Y, c, p, l, q, e, z, j'⟩ := o
    have t' := (t i u).2 ⟨d, v, v, K, U, B, Y, c, p, l, q, e, z, j'⟩
    obtain rfl := c.right_unique (idx_graph hj)
    obtain ⟨ν, hν, rfl⟩ := (cut_iff limit (one_lt_alpha.trans proper).le _).mp d
    obtain rfl := p.right_unique (idx_graph hν)
    have le : k ≤ ν := le_of_not_gt fun a => ZFSet.mem_irrefl _
      (b (idx hν) ((point_mem limit _ _).2 a))
    obtain ⟨Z, o⟩ := f.exists_table _ _ (segment_cut hν) v
    refine ⟨_, _, _, _, Z, t', p, q, o, (Read.correct l x z e o j').2 ?_⟩
    exact fun i r => (z i).2 ⟨block_incl (segment_incl hk hν le) _ (m _ r), y.2 _ r⟩

end OrdinalRecursion.Splitting.Friedman.Levels
