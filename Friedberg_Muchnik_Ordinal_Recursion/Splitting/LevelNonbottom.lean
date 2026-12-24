module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelMaximum

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {L K V U N X P T W z : Obj height.{u}} {F A B D : Obj height.{u} → Prop}
  {E : Obj height.{u} → Obj height → Prop} {g : Ordinal.{u} → Ordinal}

theorem strict_of_offers (a : Offers A B) (b : StrictPredicate Mem B) : StrictPredicate Mem A := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  obtain ⟨R, r, y⟩ := a
  exact ((r.apply (Term.coord 0).lift .last).conj (b.apply .last)).ex.congr fun w => (y _).symm

def Extract (L : Obj height.{u}) (g : Ordinal.{u} → Ordinal) (E : Obj height → Obj height → Prop)
    (U X : Obj height) :=
  Mem U L ∧ ∃ i j N, Graph omegaOne alephL i U ∧ Graph omegaOne g i j ∧
    Graph omegaOne alephL j N ∧ Verified E U N X

theorem extract_strict (L : Obj height.{u}) (n : Native2 Mem E)
    (m : InternalMap height omegaOne omegaOne g) : StrictGraph Mem (Extract L g E) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  let d := coords (α := Obj height.{u}) 2
  have u := @Term.coord (Obj height.{u}) 2 0
  have x := @Term.coord (Obj height.{u}) 2 1
  have i := (Term.last (v := d)).lift.lift
  have j := (Term.last (v := Bind d)).lift
  have r := enumeration limit.{u} proper
  have a := (r.bounded i u.lift.lift.lift).conj ((m.bounded i j).conj (r.bounded j .last))
  have b := verified_strict n u.lift.lift.lift .last x.lift.lift.lift
  refine ((SigmaOne.matrix (.mem u (.param L))).strict.conj
    ((SigmaOne.matrix a).strict.conj b).ex.ex.ex).congr ?_
  intro w
  simp only [Extract, and_assoc]

theorem extract_exact (l : Included L rows) (f : Matrix F)
    (b : StrictPredicate Mem (Higher L F)) : ∃ R, StrictGraph Mem R ∧
    (∀ U X, R U X → Mem U L ∧ Exact (fun z => ¬ F z) (block U) X) ∧
    ∀ U X, Mem U L → Card U → Exact (fun z => ¬ F z) (block U) X → R U X := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have n : StrictGraph Mem (fun U X => Higher L F (pair U X)) := by
    have a := (@Term.coord (Obj height.{u}) 2 0).lift
    have c := (@Term.coord (Obj height.{u}) 2 1).lift
    refine ((SigmaOne.matrix (Term.last.simple.eq (a.simple_pair c))).strict.conj
      (b.apply .last)).ex.congr ?_
    exact fun _ => ⟨fun ⟨_, e, p⟩ => (congrArg (Higher L F) e).mp p, fun p => ⟨_, rfl, p⟩⟩
  obtain ⟨E, e, o⟩ := strict_claim n
  obtain ⟨g, m, w⟩ := witness_bound l f e o
  refine ⟨_, extract_strict L e m, ?_, ?_⟩
  · rintro U X ⟨a, _, _, N, ⟨i, hi, eq, u⟩, ⟨j, _, s, v⟩, ⟨k, hk, t, r⟩, y⟩
    obtain rfl := toZFSet_injective (eq.trans s.symm)
    obtain rfl := toZFSet_injective (v.trans t.symm)
    obtain rfl : U = segment hi := Subtype.ext u.symm
    obtain rfl : N = segment hk := Subtype.ext r.symm
    exact ⟨a, (verified_iff (segment_cut hi) (segment_cut hk) a (w _ hi _ hk rfl) o).1 y⟩
  · rintro U X a ⟨i, hi, u⟩ x
    obtain rfl : U = segment hi := Subtype.ext u.symm
    have j := m.maps i hi
    exact ⟨a, _, _, _, idx_graph hi, ⟨i, hi, rfl, rfl⟩, idx_graph j,
      (verified_iff (segment_cut hi) (segment_cut j) a (w _ hi _ j rfl) o).2 x⟩

theorem strict_of_maxima (l : Included L rows) (c : Unbounded L) (f : Matrix F)
    {R : Obj height.{u} → Obj height → Prop} (r : StrictGraph Mem R)
    (s : ∀ U X, R U X → Mem U L ∧ Exact (fun z => ¬ F z) (block U) X)
    (a : ∀ U X, Mem U L → Exact (fun z => ¬ F z) (block U) X → R U X) :
    StrictPredicate Mem (Success F) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have p := (@Term.coord (Obj height.{u}) 1 0).lift.lift
  have u := (Term.last (v := coords (α := Obj height.{u}) 1)).lift
  have b := bounded_included p.simple Term.last.simple
  refine ((r.apply u .last).conj (SigmaOne.matrix b).strict).ex.ex.congr ?_
  intro w
  constructor
  · rintro ⟨U, X, t, y⟩
    obtain ⟨m, x⟩ := s _ _ t
    exact (success_of_exact (l _ m) x).subset y
  · rintro ⟨⟨T, m, v⟩, d⟩
    obtain ⟨U, j, o⟩ := c _ m
    obtain ⟨X, x⟩ := f.maximum (l _ j)
    exact ⟨U, X, a U X j x, fun z y => (x z).2
      ⟨incl_prod o (fun _ e => e) z (v _ y), d z y⟩⟩

theorem lists_strict_iff (l : Included L rows) (c : Unbounded L)
    (k : ∀ U, Mem U L → Card U) (f : Matrix F) :
    StrictPredicate Mem (Lists L F) ↔ StrictPredicate Mem (Success F) := by
  constructor
  · intro b
    have t := strict_of_offers (lists_iff_higher l c f).2 b
    obtain ⟨R, r, s, a⟩ := extract_exact l f t
    exact strict_of_maxima l c f r s (fun U X d => a U X d (k _ d))
  exact strict_of_offers ((lists_equivalent l c f).1.trans limit (offers_to_matrix l f))

end OrdinalRecursion.Splitting.Friedman.Levels
