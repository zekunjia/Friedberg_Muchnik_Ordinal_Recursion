module

public import Friedberg_Muchnik_Ordinal_Recursion.PairBijection

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β δ μ ρ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}

def RowAt (H x y : Obj β) : Prop := Mem (orderedObj x y) H

def InjectionTable (D C H : Obj β) : Prop :=
  (∀ x, Mem x D → ∃ y, Mem y C ∧ RowAt H x y) ∧
  ∀ x, Mem x D → ∀ z, Mem z D → ∀ y, Mem y C → ∀ w, Mem w C →
    RowAt H x y → RowAt H z w → (x = z ↔ y = w)

section BoundedTests

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {H x y D C : Γ → Obj β}
  {p q : Γ → Prop}

theorem Bounded.rowAt (ht : Term v H) (hx : Term v x) (hy : Term v y) :
    Bounded Mem v (fun a => RowAt (H a) (x a) (y a)) :=
  (hx.simple_pair hy).mem ht.simple

theorem Bounded.implies (hp : Bounded (@Mem β) v p) (hq : Bounded Mem v q) :
    Bounded Mem v (fun w => p w → q w) :=
  (hp.conj hq.neg).neg.congr fun _ => not_and_not_right

theorem Bounded.injectionTable (hd : Term v D) (hc : Term v C) (ht : Term v H) :
    Bounded Mem v (fun a => InjectionTable (D a) (C a) (H a)) := by
  have x := Term.last (v := v)
  have z := Term.last (v := Bind v)
  have y := Term.last (v := Bind (Bind v))
  have w := Term.last (v := Bind (Bind (Bind v)))
  have total := Bounded.ball hd (hc.lift.simple.bex
    (Bounded.rowAt ht.lift.lift x.lift .last))
  have xy := Bounded.rowAt ht.lift.lift.lift.lift x.lift.lift.lift y.lift
  have zw := Bounded.rowAt ht.lift.lift.lift.lift z.lift.lift w
  have iff := Pairing.bounded_equiv (Bounded.eq (R := Mem) x.lift.lift.lift z.lift.lift)
    (.eq y.lift w)
  exact total.conj (.ball hd (.ball hd.lift (.ball hc.lift.lift
    (.ball hc.lift.lift.lift (xy.implies (zw.implies iff))))))

end BoundedTests

theorem InjectionTable.of_graph (h : IsSuccLimit β) (hf : InternalMap β δ μ f)
    (inj : Set.InjOn f (Set.Iio δ)) {H : Obj β}
    (e : ∀ z : ZFSet.{u}, z ∈ H.val ↔ ∃ i < δ, z = ZFSet.pair i.toZFSet (f i).toZFSet) :
    InjectionTable (point h hf.dom) (point h hf.cod) H := by
  have read (x y : Obj β) : RowAt H x y ↔ Graph δ f x y := by
    unfold RowAt Mem
    rw [orderedObj_val, e]
    constructor
    · rintro ⟨i, hi, he⟩
      obtain ⟨a, b⟩ := pair_inj.mp he
      exact ⟨i, hi, a.symm, b.symm⟩
    · rintro ⟨i, hi, ha, hb⟩
      exact ⟨i, hi, pair_inj.mpr ⟨ha.symm, hb.symm⟩⟩
  constructor
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := (cut_iff h hf.dom.le x).mp hx
    exact ⟨point h ((hf.maps i hi).trans hf.cod), (point_mem h _ _).mpr (hf.maps i hi),
      (read _ _).mpr ⟨i, hi, rfl, rfl⟩⟩
  · intro x _ z _ y _ w _ hxy hzw
    obtain ⟨i, hi, hx, hy⟩ := (read _ _).mp hxy
    obtain ⟨j, hj, hz, hw⟩ := (read _ _).mp hzw
    rw [← Subtype.val_inj, ← Subtype.val_inj (a := y), ← hx, ← hz, ← hy, ← hw,
      toZFSet_injective.eq_iff, toZFSet_injective.eq_iff]
    exact ⟨congrArg f, inj hi hj⟩

theorem InternalTarget.table (h : IsSuccLimit β) (hd : δ < β) (hm : μ < β)
    (ht : InternalTarget β δ μ) :
    ∃ H, InjectionTable (point h hd) (point h hm) H := by
  obtain ⟨f, hf, inj⟩ := ht
  obtain ⟨H, e⟩ := hf.graph
  exact ⟨H, .of_graph h hf inj e⟩

theorem InjectionTable.target (h : IsSuccLimit β) (hd : δ < β) (hm : μ < β)
    {H : Obj β} (ht : InjectionTable (point h hd) (point h hm) H) :
    InternalTarget β δ μ := by
  have val (i : Ordinal.{u}) (hi : i < δ) : ∃ j : Ordinal.{u}, ∃ hj : j < μ,
      RowAt H (point h (hi.trans hd)) (point h (hj.trans hm)) := by
    obtain ⟨y, hy, he⟩ := ht.1 (point h (hi.trans hd)) ((point_mem h _ _).mpr hi)
    obtain ⟨j, hj, rfl⟩ := (cut_iff h hm.le y).mp hy
    exact ⟨j, hj, he⟩
  let f := fun i => if hi : i < δ then (val i hi).choose else 0
  have ev (i : Ordinal.{u}) (hi : i < δ) : ∃ hj : f i < μ,
      RowAt H (point h (hi.trans hd)) (point h (hj.trans hm)) := by
    simp only [f, dite_eq_left hi]
    exact (val i hi).choose_spec
  refine ⟨f, InternalMap.of_bounded h hd hm (fun i hi => (ev i hi).choose) ?_, ?_⟩
  · intro Γ v x y hx hy
    apply ((Bounded.cut h hd.le hx).conj ((Bounded.cut h hm.le hy).conj
      (.rowAt (.param H) hx hy))).congr
    intro w
    constructor
    · rintro ⟨cx, cy, he⟩
      obtain ⟨i, hi, eq⟩ := (cut_iff h hd.le _).mp cx
      obtain ⟨hj, er⟩ := ev i hi
      rw [eq] at he
      have hye := (ht.2 _ ((point_mem h _ _).mpr hi) _ ((point_mem h _ _).mpr hi)
        _ ((point_mem h _ _).mpr hj) _ cy er he).mp rfl
      exact ⟨i, hi, congrArg Subtype.val eq.symm, congrArg Subtype.val hye⟩
    · rintro ⟨i, hi, ha, hb⟩
      obtain ⟨hj, er⟩ := ev i hi
      have h₁ : x w = point h (hi.trans hd) := Subtype.ext ha.symm
      have h₂ : y w = point h (hj.trans hm) := Subtype.ext hb.symm
      rw [h₁, h₂]
      exact ⟨(cut_point h _).mpr hi, (cut_point h _).mpr hj, er⟩
  · intro i hi j hj e
    obtain ⟨hi', ei⟩ := ev i hi
    obtain ⟨hj', ej⟩ := ev j hj
    exact (point_eq h _ _).mp ((ht.2 _ ((point_mem h _ _).mpr hi) _ ((point_mem h _ _).mpr hj)
      _ ((point_mem h _ _).mpr hi') _ ((point_mem h _ _).mpr hj') ei ej).mpr
      ((point_eq h _ _).mpr e))

theorem InternalTarget.enlarge (ht : InternalTarget β δ μ) (hle : μ ≤ ρ) (hr : ρ < β) :
    InternalTarget β δ ρ := by
  obtain ⟨f, hf, inj⟩ := ht
  exact ⟨f, ⟨hf.dom, hr, fun i hi => (hf.maps i hi).trans_le hle, hf.graph⟩, inj⟩

end

end OrdinalRecursion
