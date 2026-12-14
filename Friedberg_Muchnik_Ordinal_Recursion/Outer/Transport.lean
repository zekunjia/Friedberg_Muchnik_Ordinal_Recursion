module

public import Friedberg_Muchnik_Ordinal_Recursion.Outer.Club
public import Friedberg_Muchnik_Ordinal_Recursion.Outer.Selection

namespace OrdinalRecursion

@[expose] public section

open Order Ordinal ZFSet Hull MatrixTest

universe u

variable {β μ σ τ y : Ordinal.{u}} {h : IsSuccLimit β} {a : SuccessorData β σ μ}
  {H : Set (Obj β)} {n : ℕ} {P : Obj β → Prop}

theorem BoundedHull.trace_above (t : BoundedHull h a H y) (g : IsSuccLimit τ)
    (gt : height H < τ) (e : RudExpr (n + 3)) (r : Fin n → H) :
    ∃ Z : ZFSet.{u}, Z ∈ S τ ∧ ∀ x : Obj β, x.val ∈ Z ↔
      Cut y x ∧ Succeeds e (fun i => (r i).val) x := by
  let f : H → Obj τ := fun z => ⟨collapse z,
    S_mono gt.le ((t.hull.condensation h) ▸ collapse_mem_range z)⟩
  let b : Obj τ := ⟨collapsed H, by
    rw [t.hull.condensation h, ← C_eq_S t.hull.height_limit]
    exact (C_mem_S g).mpr gt⟩
  let c := fun i => f (r i)
  let D := point g (t.below.trans gt)
  have same (x : Obj β) (hx : Cut y x) (u : Obj τ) (eu : x.val = u.val) :
      Succeeds e (fun i => (r i).val) x ↔ Relativized e c b u := by
    obtain ⟨xm, eq⟩ := t.fixed x hx
    have fx : f ⟨x, xm⟩ = u := Subtype.ext (eq.trans eu)
    have tr (z : H) : Holds e (fun i => (r i).val) x z.val ↔
        ∃ w, Mem w b ∧ (e.evalObj (args w u (f z) c)).val ≠ ∅ := by
      have he := transfer_obj t.hull e r ⟨x, xm⟩ z f (fun _ => rfl)
      rw [fx] at he
      exact he
    refine (succeeds_transfer h t.hull t.outside e r ⟨x, xm⟩).trans ?_
    constructor
    · rintro ⟨z, no⟩
      exact ⟨f z, collapse_mem_range z, mt (tr z).mpr no⟩
    · rintro ⟨v, hv, no⟩
      obtain ⟨z, hz⟩ := mem_range.mp (show v.val ∈ collapsed H from hv)
      have ev : f z = v := Subtype.ext hz
      subst v
      exact ⟨z, mt (tr z).mp no⟩
  obtain ⟨Z, hz⟩ := (relativized_bounded g e c b).separate (p := Relativized e c b) D
  refine ⟨Z.val, Z.property, fun x => ?_⟩
  constructor
  · intro hx
    let u := objOfMem (y := Z) hx
    obtain ⟨d, p⟩ := (hz u).mp hx
    exact ⟨d, (same x d u rfl).mpr p⟩
  · rintro ⟨d, p⟩
    let u := objOfMem (y := D) (show x.val ∈ D.val from d)
    exact (hz u).mpr ⟨d, (same x d u rfl).mp p⟩

namespace Outer.System

variable (s : Outer.System h a)

theorem tail_trace (l : CofBelow β) (p : StrictPredicate Mem P) :
    ∃ i < σ, ∀ y, s.Good y → i < y → ∀ τ, IsSuccLimit τ →
      height (s.atCut y) < τ →
      ∃ Z : ZFSet.{u}, Z ∈ S τ ∧ ∀ x : Obj β, x.val ∈ Z ↔ Cut y x ∧ P x := by
  obtain ⟨R, nR, eq⟩ := p.rejection h
  obtain ⟨m, e, r, rfl⟩ := represent h nR
  have he : P = Succeeds e r := funext fun x => propext (eq x)
  obtain ⟨i, hi, tr⟩ := s.eventually_many r
  refine ⟨i, hi, ?_⟩
  intro y gy iy τ g gt
  rw [he]
  exact (s.at_good l gy).trace_above g gt e (fun j => ⟨_, tr y gy.2.1 iy j⟩)

theorem tail_prediction (l : CofBelow β) (p : StrictPredicate Mem P)
    {W : Obj β → Obj β → Obj β → Obj β → Prop} (v : Selection h (supply h l a) W) :
    ∃ i < σ, ∀ y (gy : s.Good y), i < y →
      ∀ T R B, W (point h (gy.2.1.trans a.card.1)) T R B →
      ∃ k z, Cut μ k ∧ Mem z T ∧ RowAt B k z ∧ ∀ x : Obj β, Mem x z ↔ Cut y x ∧ P x := by
  obtain ⟨i, hi, tr⟩ := s.tail_trace l p
  refine ⟨i, hi, ?_⟩
  intro y gy iy T R B w
  obtain ⟨τ, _, g, _, _, et, hr, inj, u⟩ := v.spec gy.2.1 w
  have t := s.at_good l gy
  have gt : height (s.atCut y) < τ := lt_of_not_ge fun le =>
    t.no_injection inj (S_mono le hr)
  obtain ⟨Z, hz, eq⟩ := tr y gy iy τ g gt
  have m : Z ∈ T.val := et.symm ▸ hz
  let z := objOfMem (y := T) m
  obtain ⟨k, hk, e⟩ := u.1 z m
  exact ⟨k, z, hk, m, e, eq⟩

end Outer.System
end
end OrdinalRecursion
