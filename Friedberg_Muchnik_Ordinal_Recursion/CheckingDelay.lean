module

public import Friedberg_Muchnik_Ordinal_Recursion.CheckingClub
public import Friedberg_Muchnik_Ordinal_Recursion.CheckingProduct

namespace OrdinalRecursion

@[expose] public section

open Order Ordinal ZFSet Hull

universe u

variable {β μ σ b τ y : Ordinal.{u}} {H : Set (Obj β)} {h : IsSuccLimit β}
  {a : SuccessorData β σ μ}

namespace BoundedHull

theorem lt (t : BoundedHull h a H b) : b < σ := t.below.trans t.height_lt

theorem fixed (t : BoundedHull h a H b) (x : Obj β) (hx : Cut b x) : x ∈ Fixed H :=
  fixed_base (isOrdinal_toZFSet b).isTransitive (fun z m => ((t.cut z).mp m).2) x hx

theorem previous_lt (t : BoundedHull h a H b) : μ < b :=
  (cut_point h _).mp ((t.cut _).mpr ⟨(cut_point h _).mpr a.smaller, t.previous⟩)

theorem previous_eq (t : BoundedHull h a H b) :
    t.hull.imageObj h ⟨point h a.previous.1, t.previous⟩ = point h a.previous.1 :=
  Subtype.ext (t.fixed _ ((cut_point h a.previous.1).mpr t.previous_lt)).choose_spec

theorem no_injection (t : BoundedHull h a H b) {T : Obj β}
    (i : InjectionTable (point h (t.lt.trans a.card.1)) (point h a.previous.1) T) :
    T.val ∉ S (height H) := by
  intro m
  rw [← t.hull.condensation h] at m
  obtain ⟨u, hu⟩ := mem_range.mp m
  have tr := t.hull.collapse_injection h ⟨point h a.card.1, t.top⟩
    ⟨point h a.previous.1, t.previous⟩ u
  have top : t.hull.imageObj h ⟨point h a.card.1, t.top⟩ = point h (t.lt.trans a.card.1) :=
    Subtype.ext t.image
  have eq : t.hull.imageObj h u = T := Subtype.ext hu
  rw [t.previous_eq, top, eq] at tr
  exact a.card.2 μ a.smaller ((tr.mpr i).target h a.card.1 a.previous.1)

theorem injection_inside (t : BoundedHull h a H b) (hy : y < b) :
    ∃ R : Obj β, R.val ∈ S (height H) ∧
      InjectionTable (point h ((hy.trans t.lt).trans a.card.1)) (point h a.previous.1) R := by
  have ys := hy.trans t.lt
  let x := point h (ys.trans a.card.1)
  obtain ⟨m, eq⟩ := t.fixed x ((cut_point h _).mpr hy)
  have rt := (small_below h a.card.1.le a.smaller a.infinite a.greatest y ys).table h
    (ys.trans a.card.1) a.previous.1
  obtain ⟨R, hr, inj⟩ := t.hull.reflect_injection m t.previous rt
  have tr := t.hull.collapse_injection h ⟨x, m⟩ ⟨_, t.previous⟩ ⟨R, hr⟩
  have ex : t.hull.imageObj h ⟨x, m⟩ = x := Subtype.ext eq
  rw [ex, t.previous_eq] at tr
  refine ⟨_, ?_, tr.mp inj⟩
  rw [← t.hull.condensation h]
  exact collapse_mem_range (H := H) ⟨R, hr⟩

end BoundedHull

namespace Outer

def Delay (h : IsSuccLimit β) (a : SuccessorData β σ μ) (x : Obj β)
    (τ : Ordinal.{u}) (R : Obj β) : Prop :=
  IsSuccLimit τ ∧ τ < σ ∧ μ < τ ∧ Cut τ x ∧ R.val ∈ S τ ∧
    InjectionTable x (point h a.previous.1) R

theorem delay_exists (h : IsSuccLimit β) (l : CofBelow β) (a : SuccessorData β σ μ) (hy : y < σ) :
    ∃ τ R, Delay h a (point h (hy.trans a.card.1)) τ R := by
  obtain ⟨H, b, t, lt, _⟩ := strict_hull_bound h l a hy (n := 0) (fun i => Fin.elim0 i)
  obtain ⟨R, ins, inj⟩ := t.injection_inside lt
  exact ⟨_, R, t.hull.height_limit, t.height_lt, t.previous_lt.trans t.below,
    (cut_point h _).mpr (lt.trans t.below), ins, inj⟩

theorem Delay.above {R : Obj β} (t : BoundedHull h a H y)
    (d : Delay h a (point h (t.lt.trans a.card.1)) τ R) : height H < τ := by
  apply lt_of_not_ge
  intro le
  exact t.no_injection d.2.2.2.2.2 (S_mono le d.2.2.2.2.1)

theorem pass_change {γ : Ordinal.{u}} {n : ℕ} (e : RudExpr n)
    (x : Fin n → Obj β) (y : Fin n → Obj γ) (eq : ∀ i, (x i).val = (y i).val) :
    TestCode.Pass e x ↔ TestCode.Pass e y := by
  change e.eval (fun i => (x i).val) ≠ ∅ ↔ e.eval (fun i => (y i).val) ≠ ∅
  rw [funext eq]

theorem injection_change {γ : Ordinal.{u}} {D C T : Obj β} {D' C' T' : Obj γ}
    (d : D.val = D'.val) (c : C.val = C'.val) (t : T.val = T'.val) :
    InjectionTable D C T ↔ InjectionTable D' C' T' := by
  have e := pass_change TestCode.injection ![T, D, C] ![T', D', C'] (by
    intro i
    exact Fin.cases t (fun j => Fin.cases d (fun k => Fin.cases c (fun m => Fin.elim0 m) k) j) i)
  rw [TestCode.pass_injection, TestCode.pass_injection] at e
  exact e

theorem small_inside (h : IsSuccLimit β) (l : CofBelow β) (a : SuccessorData β σ μ) (hy : y < σ) :
    ∃ γ < σ, IsSuccLimit γ ∧ y < γ ∧ μ < γ ∧ InternalTarget γ y μ := by
  obtain ⟨γ, R, g, t, m, cy, hr, inj⟩ := delay_exists h l a hy
  have u := (cut_point h _).mp cy
  have i : InjectionTable (point g u) (point g m) (⟨R.val, hr⟩ : Obj γ) :=
    (injection_change (D' := point g u) (C' := point g m) (T' := ⟨R.val, hr⟩)
      (D := point h (hy.trans a.card.1)) (C := point h a.previous.1) (T := R)
      rfl rfl rfl).mp inj
  exact ⟨_, t, g, u, m, i.target g u m⟩

end Outer
end
end OrdinalRecursion
