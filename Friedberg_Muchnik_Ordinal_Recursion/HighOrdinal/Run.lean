module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Trace

@[expose] public section

namespace OrdinalRecursion.HighOrdinal

universe u

open High (field fst_pair snd_pair)
open Eval (pair)

open Balanced renaming isLimit → limit

variable {β : Ordinal.{u}} [Balanced β] {p : Predicate β}

theorem merge (hp : Checked p) (n : CofinalityIndex β)
    (ih : ∀ m < n, ∃ W, Covers p (number m) W) :
    ∃ U, Good p U ∧ ∀ i, Mem i (number n) → ∃ r, Mem r U ∧ High.field 0 r = i := by
  have h : ∀ i, Cut n.val i → ∃ W, Covers p i W := by
    intro i hi
    obtain ⟨m, hm, rfl⟩ := mem_number (n := n) hi
    exact ih m hm
  obtain ⟨B, b⟩ := proper_native_collection limit n.property (covers_native hp) h
  obtain ⟨D, g⟩ := Bounded.separate (p := Good p) (bounded_good hp (Term.coord 0).simple) B
  let U : Obj β := ⟨ZFSet.sUnion D.val, (S_rudClosed _).sUnion D.property⟩
  have incl (W : Obj β) (e : Mem W D) : Eval.Extends W U :=
    fun _ t => ZFSet.mem_sUnion_of_mem t e
  refine ⟨U, ?_, ?_⟩
  · intro r hr
    obtain ⟨w, e, r'⟩ := ZFSet.mem_sUnion.1 hr
    let W := objOfMem (y := D) e
    exact (((g W).1 e).2 r r').grow (incl W e)
  · intro i hi
    obtain ⟨W, hw, a, r, hr, he⟩ := b i hi
    exact ⟨r, incl W ((g W).2 ⟨hw, a⟩) r hr, he⟩

theorem past_exists (U t : Obj β) (h : ∀ i, Mem i t → ∃ r, Mem r U ∧ High.field 0 r = i) :
    ∃ X, Past U t X := by
  obtain ⟨j, a, b⟩ := level_with_zero U
  have v := level_trans j
  have bound (r d : Obj β) (hr : Mem r U) (hd : Mem d (High.field 4 r)) : Mem d (level j) :=
    v.mem_trans hd (field_in v b (x := r) (v.mem_trans hr a) 4)
  obtain ⟨X, g⟩ := Bounded.separate (p := Prior U t)
    (bounded_prior (Term.param U).simple (Term.param t).simple (Term.coord 0).simple) (level j)
  refine ⟨X, fun d hd => ((g d).1 hd).2, ?_⟩
  intro i hi
  obtain ⟨r, hr, rfl⟩ := h i hi
  exact ⟨r, hr, rfl, fun d hd => (g d).2 ⟨bound r d hr hd, r, hr, hi, hd⟩⟩

theorem covers_total (hp : Checked p) (n : CofinalityIndex β) : ∃ W, Covers p (number n) W := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    obtain ⟨U, g, v⟩ := merge hp n ih
    obtain ⟨X, hx⟩ := past_exists U (number n) v
    obtain ⟨F, f, _⟩ := update_exists hp (level n) X
    obtain ⟨w, hw⟩ := (pool_iff _ _).1 (has_level n)
    let s := pair (number n) (pair (level n) (pair w (pair X (pair F zero))))
    have a : Row p U s := by
      simp only [Row, s, field, fst_pair, snd_pair]
      exact ⟨hw, hx, f⟩
    have e : High.field 0 s = number n := fst_pair _ _
    refine ⟨Eval.add s U, ?_, s, Eval.mem_add.mpr (.inl rfl), e⟩
    intro r hr
    rcases Eval.mem_add.mp hr with rfl | h
    · exact a.grow (Eval.extends_add _ _)
    · exact (g r h).grow (Eval.extends_add _ _)

end OrdinalRecursion.HighOrdinal

end
