module

public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.Successors
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.Exhaustion

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β δ γ i j b : Ordinal.{u}} {H G x y : Obj β}
  {f : Ordinal.{u} → Ordinal.{u}}

theorem NativeMap.totalOn (h : IsSuccLimit β) (hf : NativeMap β δ γ f) :
    TotalOn δ (@Graph β δ f) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := (cut_iff h hf.dom x).mp hx
  refine ⟨point h ((hf.maps i hi).trans_le hf.cod), ⟨i, hi, rfl, rfl⟩, ?_⟩
  exact fun _ he => Graph.right_unique he ⟨i, hi, rfl, rfl⟩

theorem NativeMap.of_relation (h : IsSuccLimit β) (hd : δ ≤ β) (hg : γ ≤ β)
    {E : Obj β → Obj β → Prop} (n : Native2 Mem E)
    (dom : ∀ x y, E x y → Cut δ x) (cod : ∀ x y, E x y → Cut γ y) (tot : TotalOn δ E) :
    ∃ f, NativeMap β δ γ f ∧ ∀ x y, Graph δ f x y ↔ E x y := by
  have val (i) (hi : i < δ) : ∃ j : Ordinal.{u}, ∃ hj : j < γ,
      E (point h (hi.trans_le hd)) (point h (hj.trans_le hg)) := by
    obtain ⟨y, e, _⟩ := tot (point h (hi.trans_le hd)) ((cut_point h _).mpr hi)
    obtain ⟨j, hj, rfl⟩ := (cut_iff h hg y).mp (cod _ _ e)
    exact ⟨j, hj, e⟩
  let f := fun i => if hi : i < δ then (val i hi).choose else 0
  have spec (i) (hi : i < δ) : ∃ hj : f i < γ,
      E (point h (hi.trans_le hd)) (point h (hj.trans_le hg)) := by
    simp only [f, dite_eq_left hi]
    exact (val i hi).choose_spec
  have eq (x y : Obj β) : Graph δ f x y ↔ E x y := by
    constructor
    · rintro ⟨i, hi, ex, ey⟩
      obtain ⟨hj, e⟩ := spec i hi
      have eqx : x = point h (hi.trans_le hd) := Subtype.ext ex.symm
      have eqy : y = point h (hj.trans_le hg) := Subtype.ext ey.symm
      rwa [eqx, eqy]
    · intro e
      obtain ⟨i, hi, rfl⟩ := (cut_iff h hd x).mp (dom _ _ e)
      obtain ⟨hj, ey⟩ := spec i hi
      exact ⟨i, hi, rfl, congrArg Subtype.val ((tot _ (dom _ _ e)).unique ey e)⟩
  exact ⟨f, ⟨hd, hg, fun i hi => (spec i hi).choose,
    SigmaOne.congr n (fun _ => (eq _ _).symm)⟩, eq⟩

namespace Scale

theorem entry_point (h : IsSuccLimit β) (hj : j < β) (hb : b < β) :
    RowAt H (point h hj) (point h hb) ↔ OrdinalEntry H j b := Iff.rfl

def Above (H : Obj β) (i b : Ordinal.{u}) : Prop :=
  b < projectum β ∧ projectumCof β ≤ b ∧
    ∀ j < projectumCof β, j ≤ i → ∀ a < projectum β, OrdinalEntry H j a → a < b

def Upper (H x y : Obj β) : Prop :=
  Cut (projectum β) y ∧ ¬Cut (projectumCof β) y ∧ ∀ j, Cut (projectumCof β) j →
    ∀ a, Cut (projectum β) a → (Mem j x ∨ j = x) → RowAt H j a → Mem a y

def Best (H x y : Obj β) : Prop := Upper H x y ∧ ∀ z, Mem z y → ¬Upper H x z

theorem upper_point (h : IsSuccLimit β) (hi : i < β) (hb : b < β) :
    Upper H (point h hi) (point h hb) ↔ Above H i b := by
  rw [Upper, cut_point, cut_point, not_lt]
  have dp := (projectumCof_le h).trans (projectum_le h)
  constructor
  · rintro ⟨hp, ge, all⟩
    refine ⟨hp, ge, ?_⟩
    intro j hj le a ha e
    have hj' := hj.trans_le dp
    have ha' := ha.trans_le (projectum_le h)
    exact (point_mem h _ _).mp (all (point h hj') ((cut_point h _).mpr hj)
      (point h ha') ((cut_point h _).mpr ha)
      (le.lt_or_eq.imp (point_mem h _ _).mpr (point_eq h _ _).mpr) ((entry_point h _ _).mpr e))
  · rintro ⟨hp, ge, all⟩
    refine ⟨hp, ge, ?_⟩
    intro x hx y hy le e
    obtain ⟨j, hj, rfl⟩ := (cut_iff h dp x).mp hx
    obtain ⟨a, ha, rfl⟩ := (cut_iff h (projectum_le h) y).mp hy
    rw [point_mem, point_eq, ← le_iff_lt_or_eq] at le
    exact (point_mem h _ _).mpr (all j hj le a ha ((entry_point h _ _).mp e))

theorem Best.least (h : IsSuccLimit β) (hi : i < β) (hb : b < β)
    (v : Best H (point h hi) (point h hb)) {c : Ordinal.{u}} (hc : Above H i c) : b ≤ c := by
  apply le_of_not_gt
  intro lt
  exact v.2 (point h (lt.trans hb)) ((point_mem h _ _).mpr lt)
    ((upper_point h _ _).mpr hc)

theorem Best.unique (h : IsSuccLimit β) (hi : i < β)
    (v : Best H (point h hi) x) (w : Best H (point h hi) y) : x = y := by
  obtain ⟨a, ha, rfl⟩ := (cut_iff h (projectum_le h) x).mp v.1.1
  obtain ⟨b, hb, rfl⟩ := (cut_iff h (projectum_le h) y).mp w.1.1
  exact (point_eq h _ _).mpr (le_antisymm (v.least h _ _ ((upper_point h _ _).mp w.1))
    (w.least h _ _ ((upper_point h _ _).mp v.1)))

theorem best_exists (h : IsSuccLimit β) (hi : i < β) (ok : ∃ b, Above H i b) :
    ∃! y, Best H (point h hi) y := by
  obtain ⟨b, hb, first⟩ := wellFounded_lt.has_min {b | Above H i b} ok
  have hb' := (show Above H i b from hb).1.trans_le (projectum_le h)
  have best : Best H (point h hi) (point h hb') := by
    refine ⟨(upper_point h _ _).mpr hb, ?_⟩
    intro z hz e
    obtain ⟨t, ht, rfl⟩ := (cut_iff h hb'.le z).mp hz
    exact first _ ((upper_point h _ _).mp e) ht
  exact ⟨_, best, fun _ e => e.unique h _ best⟩

theorem bounded_upper (h : IsSuccLimit β) (l : CofBelow β)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {H x y : Γ → Obj β}
    (ht : Term v H) (hx : Term v x) (hy : Term v y) :
    Bounded Mem v (fun w => Upper (H w) (x w) (y w)) := by
  have hp := l.proper h
  let D := point h (l.2.trans hp)
  let P := point h hp
  have j := Term.last (v := v)
  have t := (Bounded.mem (R := Mem) j.lift hx.lift.lift).disj (.eq j.lift hx.lift.lift)
  exact (Bounded.cut h hp.le hy).conj ((Bounded.cut h (l.2.trans hp).le hy).neg.conj
    (.ball (.param D) (.ball (.param P) (t.implies
      ((Bounded.rowAt ht.lift.lift j.lift .last).implies (.mem .last hy.lift.lift))))))

theorem bounded_best (h : IsSuccLimit β) (l : CofBelow β)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {H x y : Γ → Obj β}
    (ht : Term v H) (hx : Term v x) (hy : Term v y) :
    Bounded Mem v (fun w => Best (H w) (x w) (y w)) :=
  (bounded_upper h l ht hx hy).conj (.ball hy (bounded_upper h l ht.lift hx.lift .last).neg)

theorem prefix_bound (h : IsSuccLimit β) (l : CofBelow β)
    (hf : NativeMap β (projectumCof β) (projectum β) f)
    (hi : i < projectumCof β)
    (sub : ∀ j < projectumCof β, j ≤ i → ∀ a < projectum β, OrdinalEntry H j a → f j = a) :
    ∃ b, Above H i b := by
  have hs := (projectumCof_limit h).succ_lt hi
  obtain ⟨b, hb, all⟩ : ∃ b < projectum β, ∀ j < succ i, f j < b := by
    by_contra bad
    apply hs.not_ge
    refine recCof_min ⟨hs.le.trans (projectumCof_le h), f, hf.restrict h hs.le, ?_⟩
    intro b hb
    by_contra no
    exact bad ⟨b, hb, fun j hj => lt_of_not_ge fun ge => no ⟨j, hj, ge⟩⟩
  refine ⟨max (projectumCof β) b, max_lt l.2 hb, le_max_left _ _, ?_⟩
  intro j hj le a ha e
  rw [← sub j hj le a ha e]
  exact (all j (lt_succ_iff.mpr le)).trans_le (le_max_right _ _)

end Scale

end

end OrdinalRecursion
