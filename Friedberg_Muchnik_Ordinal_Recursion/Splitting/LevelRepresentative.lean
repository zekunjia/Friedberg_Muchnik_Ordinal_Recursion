module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelEquivalent

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {L : Obj height.{u}} {F A D : Obj height.{u} → Prop}

/-- The list test has a representative whose every enumerable binary
partition has comparable parts. Each part is below the recursive
degree or equivalent to the representative. -/
theorem representative (l : Included L rows) (c : Unbounded L) (f : Matrix F)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal limit) D) :
    ∃ A, Native1 Mem A ∧ Strong Mem D A ∧ Equivalent (positive A) (Pass L F) ∧
      FamilyDichotomy (positive A) ∧
      ∀ Y, Partition A Y →
        (∀ i, Strong Mem (Y i) D ∨ SameDegree (Y i) A) ∧
          (Strong Mem (Y false) (Y true) ∨ Strong Mem (Y true) (Y false)) := by
  obtain ⟨G, g⟩ := injection (alphabet L)
  obtain ⟨Y, y, e, R, r, one, _, o⟩ := single_translation m (test_matrix L G f)
  have b := (test_dichotomy l c G f).pullback limit r one o
  have a : Strong Mem D (join limit D Y) := le_join_left limit
  refine ⟨_, join_native limit n y, a, e.trans limit (test_offers l c g f), b, ?_⟩
  intro Z p
  have parts (i : Bool) : Strong Mem (Z i) D ∨ SameDegree (Z i) (join limit D Y) := by
    by_cases t : Strong Mem (join limit D Y) D
    · exact .inl ((p.le_of_half limit wk a i).trans t)
    · exact part_dichotomy b n m wk ⟨a, t⟩ p i
  exact ⟨parts, comparable_parts p parts a n m⟩

variable {E : Obj height.{u}} {B C : Obj height.{u} → Prop}

theorem lex_total (E : Obj height.{u}) (B C : Obj height → Prop) :
    Lex E B C ∨ Lex E C B := by
  by_cases t : Agree E B C
  · exact .inl (.inl t)
  let R := {x | Mem x E ∧ ¬ (B x ↔ C x)}
  have n : R.Nonempty := by
    obtain ⟨x, e⟩ := not_forall.mp t
    exact ⟨x, not_imp.mp e⟩
  obtain ⟨x, d, j⟩ := (InvImage.wf (fun x : Obj height => (snd x).val) ZFSet.mem_wf).has_min R n
  obtain ⟨y, ⟨⟨m, b⟩, s⟩, i⟩ := (InvImage.wf (fun x : Obj height => (fst x).val)
    ZFSet.mem_wf).has_min {y | y ∈ R ∧ snd y = snd x} ⟨x, d, rfl⟩
  have p (z) (e : Mem z E) (a : Earlier z y) : B z ↔ C z := by
    by_contra u
    rcases a with a|⟨a, h⟩
    · exact j z ⟨e, u⟩ (s ▸ a : Mem (snd z) (snd x))
    · exact i z ⟨⟨e, u⟩, a.trans s⟩ h
  by_cases a : B y
  · exact .inr (.inr ⟨y, m, fun c => b (iff_of_true a c), a, fun z e h => (p z e h).symm⟩)
  exact .inl (.inr ⟨y, m, a, Classical.byContradiction fun c => b (iff_of_false a c), p⟩)

theorem Lex.antisymm (a : Included E (block rows)) (p : Lex E B C) (q : Lex E C B) :
    Agree E B C := by
  rcases p with p|⟨x, m, b, c, u⟩
  · exact p
  rcases q with q|⟨y, n, d, e, v⟩
  · exact q.flip
  rcases Earlier.compare a m n with r|rfl|r
  · exact (b ((v _ m r).mp c)).elim
  · exact (d c).elim
  · exact (d ((u _ n r).mp e)).elim

theorem lex_of_included (h : ∀ z, Mem z E → B z → C z) : Lex E B C := by
  rcases lex_total E B C with p|p
  · exact p
  rcases p with e|⟨z, m, d, b, _⟩
  · exact .inl e.flip
  exact (d (h _ m b)).elim

theorem offers_to_matrix (l : Included L rows) (f : Matrix F) :
    Offers (Pass L F) (Success F) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  let R := fun P Q : Obj height.{u} => (∃ U, ValidList L P U) ∧
    ∀ r, Mem r P → ∀ k, Mem k L → Included k (fst r) →
      Lex (productObj k (date r)) (bit true (word r)) (bit true Q)
  have p := (@Term.coord (Obj height.{u}) 2 0).simple
  have q := (@Term.coord (Obj height.{u}) 2 1).simple
  have r := (Term.last (v := coords (α := Obj height.{u}) 2)).simple
  have k := (Term.last (v := Bind (coords (α := Obj height.{u}) 2))).simple
  have a := (bounded_included k (simple_fst r.lift)).implies
    (bounded_lex true (Long.simple_product k (simple_date r.lift)) (simple_word r.lift) q.lift.lift)
  have b : StrictGraph Mem R := (SigmaOne.matrix ((bounded_list L p).conj
    (p.ball ((Term.param L).simple.ball a)))).strict
  refine ⟨R, b, fun P => ?_⟩
  constructor
  · rintro ⟨⟨U, o⟩, g⟩
    obtain ⟨X, x⟩ := f.maximum (l _ o.1)
    refine ⟨X, ⟨⟨U, o⟩, fun e m j w u => ?_⟩, success_of_exact (l _ o.1) x⟩
    obtain ⟨_, t, s⟩ := o.2 _ m
    exact (g _ m _ w u).right (maximum_agree x (incl_prod (included_trans u s) (time_inclusion t))).flip
  · rintro ⟨Q, ⟨⟨U, o⟩, g⟩, _, d⟩
    refine ⟨⟨U, o⟩, fun e m j w u => ?_⟩
    have a := rectangle (l _ w) (o.2 _ m).2.1
    apply Lex.trans a (g _ m _ w u)
    exact lex_of_included (fun z _ n => d z n)

end OrdinalRecursion.Splitting.Friedman.Levels
