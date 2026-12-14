module

public import Friedberg_Muchnik_Ordinal_Recursion.MatrixTest.Threshold

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order ZFSet Hull

universe u

variable {β δ μ : Ordinal.{u}} {D E : Obj β}

noncomputable def productObj (D E : Obj β) : Obj β :=
  ⟨ZFSet.prod D.val E.val, (S_rudClosed β).prod D.property E.property⟩

theorem productObj_iff {r : Obj β} :
    Mem r (productObj D E) ↔ ∃ x y, r = Eval.pair x y ∧ Mem x D ∧ Mem y E := by
  constructor
  · intro hr
    obtain ⟨x, hx, y, hy, e⟩ := mem_prod.mp hr
    exact ⟨objOfMem (y := D) hx, objOfMem (y := E) hy, Subtype.ext e, hx, hy⟩
  · rintro ⟨x, y, rfl, hx, hy⟩
    exact pair_mem_prod.mpr ⟨hx, hy⟩

def TraceCarrier (D : Obj β) : Prop :=
  ∃ δ < theta β, (δ < ω → (D.val : Set ZFSet).Finite) ∧
    ∀ H : Set (Obj β), Hull H → (∀ z, Cut δ z → z ∈ Fixed H) → ∀ x, Mem x D → x ∈ Fixed H

theorem TraceCarrier.cut (h : IsSuccLimit β) (hd : δ < theta β) :
    TraceCarrier (point h ((hd.trans_le (theta_le h (names h))).trans_le (projectum_le h))) :=
  ⟨δ, hd, fun hw =>
    (hereditarilyFinite_of_rank_lt (x := δ.toZFSet) (by simpa using hw)).self,
    fun _ _ seed => seed⟩

theorem TraceCarrier.prod (d : TraceCarrier D) (e : TraceCarrier E) :
    TraceCarrier (productObj D E) := by
  obtain ⟨a, ha, fa, ua⟩ := d
  obtain ⟨b, hb, fb, ub⟩ := e
  refine ⟨max a b, max_lt ha hb, ?_, ?_⟩
  · intro hw
    have f := ((fa ((le_max_left _ _).trans_lt hw)).prod (fb ((le_max_right _ _).trans_lt hw)))
    apply (f.image (fun p => ZFSet.pair p.1 p.2)).subset
    intro r hr
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod.mp hr
    exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  · intro H hd seed r hr
    obtain ⟨x, y, rfl, hx, hy⟩ := productObj_iff.mp hr
    exact hd.fixed_basis.pair_mem
      (ua H hd (fun z t => seed z (toZFSet_subset_toZFSet_iff.mpr (le_max_left a b) t)) x hx)
      (ub H hd (fun z t => seed z (toZFSet_subset_toZFSet_iff.mpr (le_max_right a b) t)) y hy)

theorem TraceCarrier.trace (h : IsSuccLimit β) (l : CofBelow β) (d : TraceCarrier D)
    {P : Obj β → Prop} (n : StrictPredicate Mem P) : Internal (fun x => Mem x D ∧ P x) := by
  obtain ⟨δ, hd, fin, fixed⟩ := d
  exact strict_trace_fixed h l hd D fin fixed n

theorem TraceCarrier.emptyTuple (h : IsSuccLimit β) :
    TraceCarrier ((ops h).singleton (ops h).empty) := by
  obtain ⟨_, _, _, g⟩ := theta_spec h (names h)
  obtain ⟨i, hi⟩ := g.onto (ops h).empty
  obtain ⟨j, hj, _⟩ := (cut_iff h (theta_spec h (names h)).1 i).mp (g.domain _ _ hi)
  refine ⟨0, zero_le.trans_lt hj, fun _ => ?_, ?_⟩
  · change (({∅} : ZFSet.{u}) : Set ZFSet).Finite
    simpa only [coe_singleton] using Set.finite_singleton (∅ : ZFSet.{u})
  · intro H hd _ x hx
    rw [((ops h).singleton_spec _ _).mp hx]
    exact ⟨hd.basis.empty_mem hd.nonempty h, hd.collapse_empty_iff.mpr rfl⟩

noncomputable def ordinalProduct (h : IsSuccLimit β) (ds : List (Set.Iio (theta β))) : Obj β :=
  ds.foldr (fun d D => productObj (point h
    ((d.property.trans_le (theta_le h (names h))).trans_le (projectum_le h))) D)
    ((ops h).singleton (ops h).empty)

theorem ordinalProduct_trace (h : IsSuccLimit β) (l : CofBelow β)
    (ds : List (Set.Iio (theta β))) {P : Obj β → Prop} (p : StrictPredicate Mem P) :
    Internal (fun x => Mem x (ordinalProduct h ds) ∧ P x) := by
  have d : TraceCarrier (ordinalProduct h ds) := by
    induction ds with
    | nil => exact TraceCarrier.emptyTuple h
    | cons d _ ih => exact (TraceCarrier.cut h d.property).prod ih
  exact d.trace h l p

theorem TraceCarrier.pairs (h : IsSuccLimit β) (l : CofBelow β)
    (d : TraceCarrier D) (e : TraceCarrier E)
    {P : Obj β → Obj β → Prop} (n : StrictGraph Mem P) :
    ∃ T : Obj β, ∀ r, Mem r T ↔ ∃ x y, r = Eval.pair x y ∧ Mem x D ∧ Mem y E ∧ P x y := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let Q := fun r => ∃ x y, r = Eval.pair x y ∧ P x y
  have nq : StrictPredicate Mem Q := by
    have r := @Term.coord (Obj β) 1 0
    have x := Term.last (v := coords (α := Obj β) 1)
    have a := r.lift.lift.simple.eq (Eval.simple_pair x.lift.simple Term.last.simple)
    exact ((SigmaOne.matrix a).strict.conj (n.apply x.lift .last)).ex.ex
  obtain ⟨T, t⟩ := (d.prod e).trace h l nq
  refine ⟨T, fun r => (t r).symm.trans ?_⟩
  change Mem r (productObj D E) ∧ Q r ↔ _
  rw [productObj_iff]
  constructor
  · rintro ⟨⟨x, y, rfl, hx, hy⟩, a, b, eq, p⟩
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp eq
    exact ⟨_, _, rfl, hx, hy, p⟩
  · rintro ⟨x, y, e, hx, hy, p⟩
    exact ⟨⟨x, y, e, hx, hy⟩, x, y, e, p⟩

theorem StrictGraph.bounded_binary (h : IsSuccLimit β) (l : CofBelow β) (hd : δ < theta β)
    (hm : μ < theta β) {P : Obj β → Obj β → Prop} (n : StrictGraph Mem P)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y : Γ → Obj β} (hx : Term v x) (hy : Term v y) :
    Bounded Mem v (fun w => Cut δ (x w) ∧ Cut μ (y w) ∧ P (x w) (y w)) := by
  obtain ⟨T, t⟩ := (TraceCarrier.cut h hd).pairs h l (TraceCarrier.cut h hm) n
  apply ((Eval.simple_pair hx.simple hy.simple).mem (Term.param T).simple).congr
  intro w
  rw [t]
  constructor
  · rintro ⟨a, b, e, ha, hb, p⟩
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp e
    exact ⟨ha, hb, p⟩
  · exact fun ⟨ha, hb, p⟩ => ⟨_, _, rfl, ha, hb, p⟩

end
end OrdinalRecursion
