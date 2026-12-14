module

public import Friedberg_Muchnik_Ordinal_Recursion.NativeTrace
public import Friedberg_Muchnik_Ordinal_Recursion.JensenFinite
import Mathlib.Data.Set.Finite.Range

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet Hull MatrixTest

universe u
variable {β δ μ : Ordinal.{u}} {P : Obj β → Prop}

namespace High

theorem finite_trace (h : IsSuccLimit β) (a : δ < ω) (P : Obj β → Prop) :
    Internal (fun x => Cut δ x ∧ P x) := by
  have d := a.trans_le (omega0_le_of_isSuccLimit h)
  let s := {x : Obj β | Cut δ x ∧ P x}
  let _ : Finite (Set.Iio δ) := finite_Iio_of_lt_omega0 a
  let f := fun i : Set.Iio δ => point h (i.property.trans d)
  have fs : s.Finite := by
    apply (Set.finite_range f).subset
    intro x hx
    obtain ⟨i, hi, rfl⟩ := (cut_iff h d.le x).1 hx.1
    exact ⟨⟨i, hi⟩, rfl⟩
  obtain ⟨Y, m, g⟩ := (S_rudClosed β).realize_finite (empty_mem_S h)
    (fs.image Subtype.val) (by rintro _ ⟨x, _, rfl⟩; exact x.property)
  refine ⟨⟨Y, m⟩, fun x => ?_⟩
  change x ∈ s ↔ x.val ∈ (Y : Set ZFSet)
  rw [g]
  exact ⟨fun u => ⟨x, u, rfl⟩, fun ⟨_, u, e⟩ => (Subtype.ext e) ▸ u⟩

theorem cardinal_trace (h : IsSuccLimit β) (hm : μ < projectum β) (om : ω ≤ μ)
    (mc : MCardinal β μ) (p : Native1 Mem P) : Internal (fun x => Cut μ x ∧ P x) := by
  have n : Native2 Mem (fun x _ => P x) := p.apply (.coord 0)
  obtain ⟨m, e, a, eq⟩ := represent h n
  have eq' : P = fun x => holds e a x x := funext fun x => congrFun (congrFun eq x) x
  rw [eq']
  have lim := mc.isSuccLimit h om
  have cl : ClosedPairs μ := fun _ _ => Pairing.code_lt_cardinal h mc om
  obtain ⟨H, hd, seed, ha, list⟩ := small_hull_parameters h (uniformization h) mc.1 lim cl a
  refine separate_on_fixed h hd (list.height_lt h (uniformization h) hm) mc.1 ?_
    e (fun i => ⟨a i, ha i⟩)
  intro x hx
  apply fixed_base (S_transitive μ) seed
  obtain ⟨i, hi, rfl⟩ := (cut_iff h mc.1.le x).1 hx
  exact (toZFSet_mem_S lim).mpr hi

theorem pullback (h : IsSuccLimit β) {f : Ordinal.{u} → Ordinal.{u}}
    (g : InternalMap β δ μ f) (inj : Set.InjOn f (Set.Iio δ))
    (t : Internal (fun y => Cut μ y ∧ ∃ x, Graph δ f x y ∧ P x)) :
    Internal (fun x => Cut δ x ∧ P x) := by
  obtain ⟨D, t⟩ := t
  have x := @Term.coord (Obj β) 1 0
  have b := (Term.param D).simple.bex (g.bounded x.lift .last)
  obtain ⟨A, a⟩ := Bounded.separate (p := fun x => ∃ y, Mem y D ∧ Graph δ f x y) b
    (point h g.dom)
  refine ⟨A, fun z => ?_⟩
  rw [a]
  apply and_congr_right
  intro hz
  obtain ⟨i, hi, rfl⟩ := (cut_iff h g.dom.le z).1 hz
  constructor
  · intro p
    let y := point h ((g.maps i hi).trans g.cod)
    have q : Graph δ f (point h (hi.trans g.dom)) y := ⟨i, hi, rfl, rfl⟩
    exact ⟨y, (t _).1 ⟨(cut_point h _).2 (g.maps i hi), _, q, p⟩, q⟩
  · rintro ⟨y, hy, j, hj, e, v⟩
    obtain ⟨_, w, ⟨k, hk, u, b⟩, pw⟩ := (t y).2 hy
    have eq := inj hk hj (toZFSet_injective (b.trans v.symm))
    have same : w = point h (hi.trans g.dom) := Subtype.ext
      (u.symm.trans ((congrArg Ordinal.toZFSet eq).trans e))
    exact same ▸ pw

end High

theorem high_ordinal_trace (h : IsSuccLimit β) : OrdinalTrace β := by
  intro δ hd P n
  rcases lt_or_ge δ ω with a | a
  · exact High.finite_trace h a P
  have d := hd.trans_le (projectum_le h)
  obtain ⟨f, g, inj⟩ := internalCardinality_spec h d
  have t : Native1 Mem (fun y => ∃ x, Graph δ f x y ∧ P x) := by
    have y := @Term.coord (Obj β) 1 0
    exact ((SigmaOne.matrix (g.bounded .last y.lift)).conj (n.apply .last)).ex
  exact High.pullback h g inj (High.cardinal_trace h ((internalCardinality_le h d).trans_lt hd)
    (omega_le_internalCardinality h d a) (internalCardinality_mCardinal h d) t)

end OrdinalRecursion

end
