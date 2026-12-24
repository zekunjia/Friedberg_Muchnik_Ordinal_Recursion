module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanFactor
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanSupport

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet Eval

universe u
variable {F : Obj height.{u} → Prop}

theorem tag_level :
    ∃ T : Obj height.{u}, T.val.IsTransitive ∧
      ∀ i, Mem i rows → Mem (tagSupport i rows) T := by
  obtain ⟨ρ, b, l, d⟩ := levels.{u} _ proper
  let T : Obj height := ⟨S ρ, by rw [← C_eq_S l]; exact (C_mem_S limit).mpr b⟩
  refine ⟨T, S_transitive _, fun i m => ?_⟩
  obtain ⟨k, hk, rfl⟩ := (cut_iff limit proper.le _).mp m
  exact (tagSupport (point l (hk.trans d)) (point l d)).property

def Query (i y : Obj height.{u}) :=
  SectionOfCode limit i (triple i (zeroObj limit) y)

theorem query_not_strict : ¬ StrictPredicate Mem (fun i : Obj height.{u} => ∀ y, Query i y) := by
  intro s
  have t : StrictGraph Mem (fun i (_ : Obj height.{u}) => ∀ y, Query i y) := s.apply (.coord 0)
  obtain ⟨j, code⟩ := (strictGraph_iff_code limit).mp t
  have diag : (∀ y, Query j y) ↔ ∃ y, ¬ Query j y := code j (zeroObj limit)
  have p : ∀ y, Query j y := fun y => Classical.byContradiction fun no =>
    no (diag.mpr ⟨y, no⟩ y)
  obtain ⟨y, no⟩ := diag.mp p
  exact no (p y)

/-- Some matrices have no strict Σ₂ success test, even when they
are obtained from a single enumerable set by testing bounded traces. -/
theorem exists_nonstrict_matrix :
    ∃ F : Obj height.{u} → Prop, Matrix F ∧ ¬ StrictPredicate Mem (Success F) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  obtain ⟨T, tr, tags⟩ := tag_level.{u}
  obtain ⟨G, g⟩ := injection T
  obtain ⟨E, e⟩ := presentation limit.{u} cof_below.1.le
  let R := fun r k => ∃ i y, E r i ∧ E k y ∧ Query i y
  have a : Native2 Mem R := by
    have i := (Term.last (v := coords (α := Obj height.{u}) 2)).lift
    have q := simple_triple_of_terms i (.param (zeroObj limit)) .last
    have app := (FixedPoint.native limit (universalTable_spec limit)).on_simple i.simple q
    exact ((e.native.apply (Term.coord 0).lift.lift i).conj
      ((e.native.apply (Term.coord 1).lift.lift .last).conj app)).ex.ex
  let A := fun z => ∃ r k, z = Eval.pair r k ∧ R r k
  have n : Native1 Mem A := a.pack_pairs
  have entry (i r j) (h : E r i) (cj : Mem j rows) (u : RowAt G (tagSupport r rows) j) :
      Success (Factor T G A) (wholeRow j) ↔ ∀ y, Query i y := by
    have cr : Mem r rows := (show Cut alpha r from projectum_eq ▸ e.list.domain _ _ h)
    rw [row_iff tr g (tags r cr) cj u]
    constructor
    · intro pos y
      obtain ⟨k, d⟩ := e.list.onto y
      have ck : Mem k rows := (show Cut alpha k from projectum_eq ▸ e.list.domain _ _ d)
      obtain ⟨_, _, eq, i', y', r', k', v⟩ := pos _ (mem_tagSupport.mpr ⟨k, ck, rfl⟩)
      obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp eq
      exact e.list.single _ _ _ r' h ▸ e.list.single _ _ _ k' d ▸ v
    · intro q z m
      obtain ⟨k, mk, rfl⟩ := mem_tagSupport.mp m
      have c : Cut (projectum height) k := by rw [projectum_eq]; exact mk
      obtain ⟨y, d, _⟩ := e.total _ c
      exact ⟨_, _, rfl, i, y, h, d, q y⟩
  refine ⟨Factor T G A, factor_matrix g n, fun s => query_not_strict ?_⟩
  let d := coords (α := Obj height.{u}) 1
  have i := (@Term.coord (Obj height.{u}) 1 0).lift.lift.lift
  have r := (Term.last (v := d)).lift.lift
  have j := (Term.last (v := Bind d)).lift
  have t := Eval.simple_binary tagCode r.simple (Term.param rows).simple
  have w := Eval.simple_binary tagCode j.simple (Term.param time).simple
  have m := (Bounded.mem j (.param rows)).conj
    (((simple_pair t j.simple).mem (Term.param G).simple).conj (Term.last.simple.eq w))
  apply ((e.native.apply r i).strict.conj
    ((SigmaOne.matrix m).strict.conj (s.apply .last))).ex.ex.ex.congr
  intro v
  constructor
  · rintro ⟨r, j, X, h, ⟨cj, u, eq⟩, p⟩
    change X = wholeRow j at eq
    exact (entry _ r j h cj u).mp (eq ▸ p)
  · intro q
    obtain ⟨r, h⟩ := e.list.onto (v 0)
    have mr : Mem r rows := (show Cut alpha r from projectum_eq ▸ e.list.domain _ _ h)
    obtain ⟨j, cj, u⟩ := g.1 _ (tags r mr)
    exact ⟨r, j, wholeRow j, h, ⟨cj, u, rfl⟩, (entry _ r j h cj u).mpr q⟩

end
end OrdinalRecursion.Splitting.Friedman
