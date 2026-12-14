module

public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.InjectionTable
public import Friedberg_Muchnik_Ordinal_Recursion.Names.Naming
public import Friedberg_Muchnik_Ordinal_Recursion.Pairing.Cardinals

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order ZFSet Pairing

universe u
variable {β δ μ ρ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}

def NativeTarget (β ρ μ : Ordinal.{u}) : Prop :=
  ∃ f, NativeMap β ρ μ f ∧ Set.InjOn f (Set.Iio ρ)

theorem NativeTarget.of_listing (h : IsSuccLimit β) (u : Uniformization β)
    (hr : ρ ≤ β) (hm : μ ≤ β) {E : Obj β → Obj β → Prop} (n : Native2 Mem E)
    (d : ∀ k x, E k x → Cut μ k) (s : ∀ k x y, E k x → E k y → x = y)
    (all : ∀ x, Cut ρ x → ∃ k, E k x) : NativeTarget β ρ μ := by
  let R := fun x k => Cut ρ x ∧ E k x
  have r : Native2 Mem R :=
    (SigmaOne.matrix (Bounded.cut h hr (.coord 0))).conj (n.apply (.coord 1) (.coord 0))
  obtain ⟨F, nf, sub, tot⟩ := u R r
  have unique (x : Obj β) (cx : Cut ρ x) : ∃! k, F x k := by
    obtain ⟨k, ek⟩ := all x cx
    exact tot _ ⟨k, cx, ek⟩
  have val (i : Ordinal.{u}) (hi : i < ρ) :
      ∃ j : Ordinal.{u}, ∃ hj : j < μ,
        F (point h (hi.trans_le hr)) (point h (hj.trans_le hm)) := by
    obtain ⟨k, ek, _⟩ := unique (point h (hi.trans_le hr)) ((cut_point h _).mpr hi)
    obtain ⟨j, hj, rfl⟩ := (cut_iff h hm k).mp (d k _ (sub _ _ ek).2)
    exact ⟨j, hj, ek⟩
  let g := fun i => if hi : i < ρ then (val i hi).choose else 0
  have spec (i) (hi : i < ρ) :
      ∃ hj : g i < μ, F (point h (hi.trans_le hr)) (point h (hj.trans_le hm)) := by
    simp only [g, dite_eq_left hi]
    exact (val i hi).choose_spec
  refine ⟨g, ⟨hr, hm, fun i hi => (spec i hi).choose, ?_⟩, ?_⟩
  · refine SigmaOne.congr nf ?_
    intro w
    constructor
    · intro e
      obtain ⟨i, hi, eq⟩ := (cut_iff h hr _).mp (sub _ _ e).1
      obtain ⟨hj, ek⟩ := spec i hi
      rw [← eq] at ek
      exact ⟨i, hi, congrArg Subtype.val eq.symm,
        congrArg Subtype.val ((unique _ (sub _ _ e).1).unique ek e)⟩
    · rintro ⟨i, hi, e, k⟩
      obtain ⟨hj, ek⟩ := spec i hi
      have a : w 0 = point h (hi.trans_le hr) := Subtype.ext e.symm
      have t : w 1 = point h (hj.trans_le hm) := Subtype.ext k.symm
      rw [a, t]
      exact ek
  · intro i hi j hj e
    obtain ⟨a, e₁⟩ := spec i hi
    obtain ⟨b, e₂⟩ := spec j hj
    rw [← (point_eq h (a.trans_le hm) (b.trans_le hm)).mpr e] at e₂
    exact (point_eq h _ _).mp (s _ _ _ (sub _ _ e₁).2 (sub _ _ e₂).2)

theorem NativeTarget.projectum_bound (h : IsSuccLimit β) (t : NativeTarget β (projectum β) μ) :
    projectum β ≤ μ := by
  obtain ⟨f, hf, fi⟩ := projectum_spec h
  obtain ⟨g, hg, gi⟩ := t
  exact projectum_min ⟨g ∘ f, hg.comp h hf,
    fun i hi j hj e => fi hi hj (gi (hf.maps i hi) (hf.maps j hj) e)⟩

theorem small_rows (h : IsSuccLimit β) (u : Uniformization β)
    (hr : ρ ≤ β) (hm : μ < β) (small : ∀ v < ρ, InternalTarget β v μ) :
    ∃ P : Obj β → Obj β → Obj β → Prop, Native3 Mem P ∧
      (∀ v z x y, P v z x → P v z y → x = y) ∧
      ∀ v (hv : v < ρ) x, Mem x (point h (hv.trans_le hr)) →
        ∃ z, Cut μ z ∧ P (point h (hv.trans_le hr)) z x := by
  let C := point h hm
  let R := fun v H => InjectionTable v C H
  have nr : Native2 Mem R := .matrix (.injectionTable (.coord 0) (.param C) (.coord 1))
  obtain ⟨F, nf, sub, tot⟩ := u R nr
  let P := fun v z x => Mem x v ∧ Mem z C ∧ ∃ H, F v H ∧ RowAt H x z
  refine ⟨P, ?_, ?_, ?_⟩
  · have t := @Term.coord (Obj β) 3
    exact (SigmaOne.matrix (Bounded.mem (t 2) (t 0))).conj
      ((SigmaOne.matrix (Bounded.mem (t 1) (.param C))).conj
        (((nf.apply (t 0).lift .last).conj (.matrix (.rowAt .last (t 2).lift (t 1).lift))).ex))
  · rintro v z x y ⟨hx, hz, H, he, ex⟩ ⟨hy, _, K, hk, ey⟩
    have eq := (tot v ⟨H, sub _ _ he⟩).unique he hk
    subst K
    exact ((sub _ _ he).2 x hx y hy z hz z hz ex ey).mpr rfl
  · intro v hv x hx
    obtain ⟨H, he, _⟩ := tot _ ((small _ hv).table h (hv.trans_le hr) hm)
    obtain ⟨z, hz, ez⟩ := (sub _ _ he).1 x hx
    exact ⟨z, hz, hx, hz, H, he, ez⟩

theorem NativeTarget.of_rows (h : IsSuccLimit β) (u : Uniformization β)
    (hr : ρ ≤ β) (hm : μ ≤ β) (cl : SquareClosed μ)
    {R : Obj β → Obj β → Obj β → Prop} (n : Native3 Mem R)
    (s : ∀ y z x x', R y z x → R y z x' → x = x')
    (all : ∀ x, Cut ρ x → ∃ y z, Cut μ y ∧ Cut μ z ∧ R y z x) :
    NativeTarget β ρ μ := by
  let E := fun k x => Cut μ k ∧ ∃ y z, Decode k y z ∧ R y z x
  have ne : Native2 Mem E := by
    have t := @Term.coord (Obj β) 2
    have y := Term.last (v := coords (α := Obj β) 2)
    exact (SigmaOne.matrix (Bounded.cut h hm (t 0))).conj
      ((((native_decode h).apply (t 0).lift.lift y.lift .last).conj
        (n.apply y.lift .last (t 1).lift.lift)).ex.ex)
  apply NativeTarget.of_listing h u hr hm ne (fun _ _ e => e.1)
  · rintro k x x' ⟨_, y, z, ⟨i, _, hi, hy, hz⟩, ex⟩
      ⟨_, y', z', ⟨j, _, hj, hy', hz'⟩, ex'⟩
    have ij := toZFSet_injective (hi.trans hj.symm)
    subst j
    have ey : y = y' := Subtype.ext (hy.symm.trans hy')
    have ez : z = z' := Subtype.ext (hz.symm.trans hz')
    subst y' z'
    exact s y z x x' ex ex'
  · intro x hx
    obtain ⟨y, z, hy, hz, ex⟩ := all _ hx
    obtain ⟨a, ha, rfl⟩ := (cut_iff h hm y).mp hy
    obtain ⟨b, hb, rfl⟩ := (cut_iff h hm z).mp hz
    have hk := cl a ha b hb
    exact ⟨point h (hk.trans_le hm), (cut_point h _).mpr hk, _, _,
      (decode_point h _ _ _).mpr rfl, ex⟩

theorem Graph.left_unique {x y z : Obj β} (inj : Set.InjOn f (Set.Iio δ))
    (hx : Graph δ f x z) (hy : Graph δ f y z) : x = y := by
  obtain ⟨i, hi, ex, ez⟩ := hx
  obtain ⟨j, hj, ey, ez'⟩ := hy
  have ij := inj hi hj (toZFSet_injective (ez.trans ez'.symm))
  subst j
  exact Subtype.ext (ex.symm.trans ey)

theorem Graph.right_unique {x y z : Obj β}
    (hy : Graph δ f x y) (hz : Graph δ f x z) : y = z := by
  obtain ⟨i, _, ex, ey⟩ := hy
  obtain ⟨j, _, ex', ez⟩ := hz
  have ij := toZFSet_injective (ex.trans ex'.symm)
  subst j
  exact Subtype.ext (ey.symm.trans ez)

theorem NativeTarget.of_cofinal (h : IsSuccLimit β) (u : Uniformization β)
    (hl : IsSuccLimit ρ) (hm : μ < β) (cl : SquareClosed μ)
    (small : ∀ v < ρ, InternalTarget β v μ)
    (hd : δ < ρ) (hf : NativeMap β δ ρ f)
    (cof : ∀ i < ρ, ∃ j < δ, i ≤ f j) : NativeTarget β ρ μ := by
  obtain ⟨q, hq, qi⟩ := small δ hd
  obtain ⟨P, np, sp, ep⟩ := small_rows h u hf.cod hm small
  let R := fun y z x => ∃ j v, Graph δ q j y ∧ Graph δ f j v ∧ P v z x
  have nr : Native3 Mem R := by
    have t := @Term.coord (Obj β) 3
    have j := Term.last (v := coords (α := Obj β) 3)
    exact ((SigmaOne.matrix (hq.bounded j.lift (t 0).lift.lift)).conj
      ((hf.native.apply j.lift .last).conj
        (np.apply .last (t 1).lift.lift (t 2).lift.lift))).ex.ex
  apply NativeTarget.of_rows h u hf.cod hm.le cl nr
  · rintro y z x x' ⟨j, v, ey, ev, ex⟩ ⟨j', v', ey', ev', ex'⟩
    have ej := Graph.left_unique qi ey ey'
    subst j'
    have e := Graph.right_unique ev ev'
    subst v'
    exact sp v z x x' ex ex'
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := (cut_iff h hf.cod x).mp hx
    obtain ⟨j, hj, he⟩ := cof _ (hl.succ_lt hi)
    obtain ⟨z, hz, ez⟩ := ep _ (hf.maps j hj) (point h (hi.trans_le hf.cod))
      ((point_mem h _ _).mpr (succ_le_iff.mp he))
    exact ⟨point h ((hq.maps j hj).trans hm), z, (cut_point h _).mpr (hq.maps j hj), hz,
      point h (hj.trans hq.dom), _, ⟨j, hj, rfl, rfl⟩, ⟨j, hj, rfl, rfl⟩, ez⟩

end

end OrdinalRecursion
