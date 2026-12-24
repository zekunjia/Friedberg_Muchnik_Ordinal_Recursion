module

import Mathlib.Data.Set.Finite.Range
public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.Products
public import Friedberg_Muchnik_Ordinal_Recursion.OrderType.Cardinal

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order ZFSet Hull Pairing

universe u
variable {β μ ρ δ γ : Ordinal.{u}} {X : ZFSet.{u}}

/-- Nonzero limit ordinals are unbounded below β. -/
def LimitLevels (β : Ordinal.{u}) : Prop :=
  ∀ ν < β, ∃ γ < β, IsSuccLimit γ ∧ ν < γ

theorem LimitLevels.contains (ll : LimitLevels β) (h : IsSuccLimit β)
    (P : Obj β) (b : δ < β) : ∃ γ < β, IsSuccLimit γ ∧ δ < γ ∧ P.val ∈ S γ := by
  obtain ⟨ν, n, p⟩ := mem_fine h P
  obtain ⟨γ, a, l, d⟩ := ll _ (max_lt n b)
  refine ⟨γ, a, l, (le_max_right _ _).trans_lt d, ?_⟩
  rw [← C_eq_S l]
  exact C_mono ((le_max_left _ _).trans d.le) p

theorem LimitLevels.reflect (ll : LimitLevels β) (h : IsSuccLimit β) (hr : MCardinal β ρ)
    (hl : IsSuccLimit δ) (hd : δ < ρ) (hx : X ∈ S β) (sub : X ⊆ S δ) : X ∈ S ρ := by
  have hb := hd.trans hr.1
  have mc := internalCardinality_mCardinal h hb
  have hw := omega_le_internalCardinality h hb (omega0_le_of_isSuccLimit hl)
  have l := mc.isSuccLimit h hw
  have cl : ClosedPairs (internalCardinality β δ) := fun _ _ => code_lt_cardinal h mc hw
  obtain ⟨f, hf, inj⟩ := internalCardinality_spec h hb
  obtain ⟨R, graph⟩ := hf.graph
  obtain ⟨ζ, z, _, _, xz⟩ := ll.contains h ⟨X, hx⟩ hb
  obtain ⟨γ, gb, gl, g, rg⟩ := ll.contains h R (max_lt z hb)
  have dg : δ < γ := (le_max_right _ _).trans_lt g
  have mg := (internalCardinality_le h hb).trans_lt dg
  let r : Obj γ := ⟨R.val, rg⟩
  have hg : InternalMap γ δ (internalCardinality β δ) f :=
    ⟨dg, mg, hf.maps, r, graph⟩
  let x : Obj γ := ⟨X, S_mono ((le_max_left _ _).trans g.le) xz⟩
  obtain ⟨H, hull, seed, c, E, n, d, s, all⟩ :=
    small_hull_parameters gl (uniformization gl) mg l cl ![x, r]
  have ord := hull.recover_ordinals gl hg inj l seed (R := r) (c 1) graph
  have base := hull.contains_of_ordinals gl hl dg.le ord
  have eq := Hull.fixed_subset (H := H) (x := x) (c 0)
    (fun _ hz => fixed_base (S_transitive δ) base _ (sub hz))
  have t := SmallListing.target h hull.height_limit ((height_le H gl).trans_lt gb) mc.1 n d s all
  have lt : height H < ρ := lt_of_not_ge fun le =>
    hr.2 _ ((internalCardinality_le h hb).trans_lt hd) (t.restrict h le)
  have mem := collapse_mem_range (H := H) ⟨x, c 0⟩
  rw [hull.condensation gl, eq] at mem
  exact S_mono lt.le mem

theorem LimitLevels.relations (ll : LimitLevels β) (h : IsSuccLimit β)
    (hr : MCardinal β ρ) (hw : ω < ρ) (hd : δ < ρ) (hx : X ∈ S β)
    (sub : X ⊆ ZFSet.prod δ.toZFSet δ.toZFSet) : X ∈ S ρ := by
  have cl : ClosedPairs ρ := fun _ _ => code_lt_cardinal h hr hw.le
  obtain ⟨η, e, l, b⟩ := cl.above hw hd
  apply ll.reflect h hr l e hx
  intro z hz
  obtain ⟨a, ha, t, ht, rfl⟩ := mem_prod.mp (sub hz)
  obtain ⟨i, hi, rfl⟩ := mem_toZFSet_iff.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_toZFSet_iff.mp ht
  exact pair_mem_S ((toZFSet_mem_S l).2 (hi.trans b)) ((toZFSet_mem_S l).2 (hj.trans b))

theorem ranks_of_level (h : IsSuccLimit β) (l : IsSuccLimit γ) (b : γ < β)
    {P : Obj β} (sub : P.val ⊆ S γ) :
    ∃ R, InjectionTable P (point h b) R := by
  obtain ⟨E, n, e⟩ := names l
  let D := point h b
  let least := fun (x i : Obj β) => Raised E i x ∧ ∀ j, Mem j i → ¬ Raised E j x
  let pred := fun r : Obj β => ∃ x, Mem x P ∧ ∃ i, Mem i D ∧ r = Eval.pair x i ∧ least x i
  have a : Bounded Mem (coords 1) (fun w => pred (w 0)) := by
    have r := @Term.coord (Obj β) 1 0
    have x := Term.last (v := coords (α := Obj β) 1)
    have i := Term.last (v := Bind (coords (α := Obj β) 1))
    have eq := r.lift.lift.simple.eq (Eval.simple_pair x.lift.simple i.simple)
    have e₁ := n.bounded_raised h l b i x.lift
    have e₂ := n.bounded_raised h l b .last x.lift.lift
    exact (Term.param P).simple.bex ((Term.param D).simple.bex
      (eq.conj (e₁.conj (.ball i e₂.neg))))
  obtain ⟨R, g⟩ := Bounded.separate (p := pred) a (productObj P D)
  have row (x i : Obj β) (hx : Mem x P) (hi : Mem i D) :
      RowAt R x i ↔ least x i := by
    rw [RowAt, g]
    constructor
    · rintro ⟨_, a, _, k, _, q, t⟩
      obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp q
      exact t
    · exact fun r => ⟨productObj_iff.mpr ⟨x, i, rfl, hx, hi⟩, x, hx, i, hi, rfl, r⟩
  refine ⟨R, ?_, ?_⟩
  · intro x hx
    let F := {i : Ordinal.{u} | ∃ hi : i < γ, Raised E (point h (hi.trans b)) x}
    have ne : F.Nonempty := by
      let y : Obj γ := ⟨x.val, sub hx⟩
      obtain ⟨i, t⟩ := e.onto y
      obtain ⟨k, hk, rfl⟩ := (cut_iff l (projectum_le l) i).1 (e.domain i y t)
      exact ⟨k, hk.trans_le (projectum_le l), _, y, rfl, rfl, t⟩
    obtain ⟨k, ⟨hk, q⟩, min⟩ := wellFounded_lt.has_min F ne
    let i := point h (hk.trans b)
    have hi : Mem i D := (point_mem h _ _).2 hk
    refine ⟨i, hi, (row _ _ hx hi).2 ⟨q, ?_⟩⟩
    intro j hj r
    obtain ⟨s, hs, rfl⟩ := (cut_iff h (hk.trans b).le _).mp hj
    exact min _ ⟨hs.trans hk, r⟩ hs
  · intro x hx y hy i hi j hj r t
    obtain ⟨k, hk, rfl⟩ := (cut_iff h b.le _).mp hi
    obtain ⟨s, hs, rfl⟩ := (cut_iff h b.le _).mp hj
    obtain ⟨a, b⟩ := (row _ _ hx hi).1 r
    obtain ⟨c, d⟩ := (row _ _ hy hj).1 t
    constructor
    · rintro rfl
      rw [point_eq]
      exact le_antisymm (le_of_not_gt fun lt => b _ ((point_mem h _ _).mpr lt) c)
        (le_of_not_gt fun lt => d _ ((point_mem h _ _).mpr lt) a)
    · intro eq
      obtain ⟨i, x', hi, hx, r⟩ := a
      obtain ⟨j, y', hj, hy, t⟩ := c
      have ij : i = j := Subtype.ext (hi.trans ((congrArg Subtype.val eq).trans hj.symm))
      subst j
      exact Subtype.ext (hx.symm.trans ((congrArg Subtype.val (e.single i x' y' r t)).trans hy))

theorem LimitLevels.inject (ll : LimitLevels β) (h : IsSuccLimit β) (P : Obj β) :
    ∃ μ, ∃ m : MCardinal β μ, ω ≤ μ ∧ ∃ G, InjectionTable P (point h m.1) G := by
  obtain ⟨γ, b, l, _, v⟩ := ll.contains h P h.pos
  obtain ⟨G, g⟩ := ranks_of_level h l b (P := P) (fun _ hz => (S_transitive γ).mem_trans hz v)
  have m := internalCardinality_mCardinal h b
  obtain ⟨_, k⟩ := (internalCardinality_spec h b).table h b m.1
  exact ⟨_, m, omega_le_internalCardinality h b (omega0_le_of_isSuccLimit l), g.compose k⟩

theorem finite_relations (hd : δ < ω) (sub : X ⊆ ZFSet.prod δ.toZFSet δ.toZFSet) :
    X ∈ S ω := by
  let fs := Set.Iio δ
  let _ : Finite fs := finite_Iio_of_lt_omega0 hd
  let f (u : fs × fs) := ZFSet.pair u.1.val.toZFSet u.2.val.toZFSet
  apply (S_rudClosed _).finite_subset (empty_mem_S isSuccLimit_omega0)
  · apply (Set.finite_range f).subset
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp (sub hz)
    obtain ⟨i, hi, rfl⟩ := mem_toZFSet_iff.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_toZFSet_iff.mp hb
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩
  · intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp (sub hz)
    obtain ⟨i, hi, rfl⟩ := mem_toZFSet_iff.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_toZFSet_iff.mp hb
    exact pair_mem_S ((toZFSet_mem_S isSuccLimit_omega0).2 (hi.trans hd))
      ((toZFSet_mem_S isSuccLimit_omega0).2 (hj.trans hd))

def RelationBound (β μ : Ordinal.{u}) :=
  ∀ δ < μ, ∀ X ∈ S β, X ⊆ ZFSet.prod δ.toZFSet δ.toZFSet → X ∈ S μ

theorem LimitLevels.relationBound (ll : LimitLevels β) (h : IsSuccLimit β)
    (m : MCardinal β μ) (o : ω ≤ μ) : RelationBound β μ := by
  rcases o.eq_or_lt with rfl | lt
  · exact fun _ b _ _ => finite_relations b
  · exact fun _ b _ p => ll.relations h m lt b p

theorem projectum_relationBound (h : IsSuccLimit β) (pp : projectum β < β) :
    RelationBound β (projectum β) := by
  intro δ d X hx sub
  have w := omega0_le_of_isSuccLimit (projectum_limit h)
  rcases w.eq_or_lt with eq | lt
  · rw [← eq] at d ⊢
    exact finite_relations d sub
  have cl : ClosedPairs (projectum β) := fun _ _ => code_lt_projectum h
  obtain ⟨η, e, l, b⟩ := cl.above lt d
  apply reflect_subset_of_le_projectum h (uniformization h) (projectum_mCardinal h pp)
    le_rfl l e hx
  intro z hz
  obtain ⟨a, ha, t, ht, rfl⟩ := mem_prod.mp (sub hz)
  obtain ⟨i, hi, rfl⟩ := mem_toZFSet_iff.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_toZFSet_iff.mp ht
  exact pair_mem_S ((toZFSet_mem_S l).2 (hi.trans b)) ((toZFSet_mem_S l).2 (hj.trans b))

end OrdinalRecursion.Splitting
