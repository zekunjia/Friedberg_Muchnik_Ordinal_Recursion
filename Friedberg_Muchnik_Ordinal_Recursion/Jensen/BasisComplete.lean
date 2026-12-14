module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Basis

namespace OrdinalRecursion

@[expose] public section

universe u v

open ZFSet

namespace FamilyBasis

variable {δ : Type v} {A : (δ → ZFSet.{u}) → Prop}

def Closed (A : (δ → ZFSet.{u}) → Prop) : Prop :=
  ∀ (i : Fin 7) (x y : δ → ZFSet.{u}), A x → A y →
    A (fun w => (basisExpr i).eval ![x w, y w])

variable {ι : δ → Type (u + 1)} {k a b : (w : δ) → ι w → ZFSet.{u}}

def Represented (A : (δ → ZFSet.{u}) → Prop) (k a : (w : δ) → ι w → ZFSet.{u}) : Prop :=
  ∃ r, A r ∧ ∀ (w : δ) (i y : ZFSet.{u}),
    ZFSet.pair i y ∈ r w ↔ ∃ j : ι w, i = k w j ∧ y = a w j

abbrev Extended (a : (w : δ) → ι w → ZFSet.{u}) (w : δ) :=
  Σ i : ι w, ↥(a w i)

def newKey (k a : (w : δ) → ι w → ZFSet.{u}) (w : δ) (j : Extended a w) :
    ZFSet.{u} := ZFSet.pair (k w j.1) j.2.val

theorem newKey_injective (hk : ∀ w, Function.Injective (k w))
    (a : (w : δ) → ι w → ZFSet.{u}) (w : δ) : Function.Injective (newKey k a w) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  obtain ⟨h₁, h₂⟩ := pair_inj.mp h
  have he : i = j := hk w h₁
  subst j
  have hxy : x = y := Subtype.ext h₂
  subst y
  rfl

namespace Represented

private theorem combine (ha : Represented A k a) (hb : Represented A k b)
    (h : Closed A) (hk : ∀ w, Function.Injective (k w))
    (i : Fin 7) (op : ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (hop : ∀ {x y r s : ZFSet.{u}}, ZFSet.pair x y ∈ (basisExpr i).eval ![r, s] ↔
      ∃ z t, ZFSet.pair x z ∈ r ∧ ZFSet.pair x t ∈ s ∧ y = op z t) :
    Represented A k (fun w j => op (a w j) (b w j)) := by
  obtain ⟨r, hr, er⟩ := ha
  obtain ⟨s, hs, es⟩ := hb
  refine ⟨_, h i r s hr hs, ?_⟩
  intro w x y
  simp only [hop, er, es]
  constructor
  · rintro ⟨z, t, ⟨j, rfl, rfl⟩, ⟨l, he, rfl⟩, rfl⟩
    have hj := hk w he
    subst l
    exact ⟨j, rfl, rfl⟩
  · rintro ⟨j, rfl, rfl⟩
    exact ⟨_, _, ⟨j, rfl, rfl⟩, ⟨j, rfl, rfl⟩, rfl⟩

theorem upair (ha : Represented A k a) (hb : Represented A k b)
    (h : Closed A) (hk : ∀ w, Function.Injective (k w)) :
    Represented A k (fun w j => ({a w j, b w j} : ZFSet)) :=
  ha.combine hb h hk 2 (fun x y => {x, y})
    (mem_pointwise RudExpr.upair _ (fun _ _ _ => rfl))

theorem diff (ha : Represented A k a) (hb : Represented A k b)
    (h : Closed A) (hk : ∀ w, Function.Injective (k w)) :
    Represented A k (fun w j => a w j \ b w j) :=
  ha.combine hb h hk 3 (· \ ·)
    (mem_pointwise RudExpr.diff _ (fun _ _ _ => rfl))

theorem expand (ha : Represented A k a) (h : Closed A) :
    Represented A (newKey k a) (fun _ j => j.2.val) := by
  obtain ⟨r, hr, er⟩ := ha
  refine ⟨_, h 4 r r hr hr, ?_⟩
  intro w x y
  rw [show basisExpr 4 = FamilyBasis.expand from rfl, mem_expand]
  simp only [er]
  constructor
  · rintro ⟨i, z, ⟨j, rfl, rfl⟩, hy, rfl⟩
    exact ⟨⟨j, ⟨y, hy⟩⟩, rfl, rfl⟩
  · rintro ⟨⟨j, z⟩, rfl, rfl⟩
    exact ⟨_, _, ⟨j, rfl, rfl⟩, z.property, rfl⟩

theorem pull (hb : Represented A k b) (ha : Represented A k a) (h : Closed A)
    (hk : ∀ w, Function.Injective (k w)) :
    Represented A (newKey k a) (fun w j => b w j.1) := by
  obtain ⟨r, hr, er⟩ := hb
  obtain ⟨s, hs, es⟩ := ha.expand h
  refine ⟨_, h 5 r s hr hs, ?_⟩
  intro w x y
  rw [show basisExpr 5 = FamilyBasis.pull from rfl, mem_pull]
  simp only [er, es]
  constructor
  · rintro ⟨i, z, ⟨j, rfl, rfl⟩, ⟨l, rfl, rfl⟩, he⟩
    have hj : l.1 = j := hk w (pair_inj.mp he).1
    exact ⟨l, rfl, congrArg (b w) hj.symm⟩
  · rintro ⟨j, rfl, rfl⟩
    exact ⟨_, _, ⟨j.1, rfl, rfl⟩, ⟨j, rfl, rfl⟩, rfl⟩

theorem gather (ha : Represented A k a) (h : Closed A)
    (hk : ∀ w, Function.Injective (k w))
    {g : (w : δ) → Extended a w → ZFSet.{u}}
    (hg : Represented A (newKey k a) g)
    (hb : ∀ (w : δ) (i : ι w) (x : ZFSet.{u}),
      x ∈ b w i ↔ ∃ z : ↥(a w i), x ∈ g w ⟨i, z⟩) : Represented A k b := by
  obtain ⟨r, hr, er⟩ := ha
  obtain ⟨s, hs, es⟩ := hg
  refine ⟨_, h 6 r s hr hs, ?_⟩
  intro w i y
  rw [show basisExpr 6 = FamilyBasis.gather from rfl, mem_gather]
  have hi (j : ι w) (x : ZFSet.{u}) :
      (∃ z t, ZFSet.pair (ZFSet.pair (k w j) z) t ∈ s w ∧ x ∈ t) ↔ x ∈ b w j := by
    rw [hb]
    constructor
    · rintro ⟨z, t, ht, hx⟩
      obtain ⟨⟨l, u⟩, he, rfl⟩ := (es w _ _).mp ht
      have hj : j = l := hk w (pair_inj.mp he).1
      subst l
      exact ⟨u, hx⟩
    · rintro ⟨z, hx⟩
      exact ⟨_, _, (es w _ _).mpr ⟨⟨j, z⟩, rfl, rfl⟩, hx⟩
  constructor
  · rintro ⟨⟨t, ht⟩, hy⟩
    obtain ⟨j, rfl, _⟩ := (er w _ _).mp ht
    exact ⟨j, rfl, ZFSet.ext fun x => (hy x).trans (hi j x)⟩
  · rintro ⟨j, rfl, rfl⟩
    exact ⟨⟨_, (er w _ _).mpr ⟨j, rfl, rfl⟩⟩, fun x => (hi j x).symm⟩

end Represented

theorem represented_eval (h : Closed A) {n : ℕ} (e : RudExpr n)
    (hk : ∀ w, Function.Injective (k w))
    {v : (w : δ) → ι w → Fin n → ZFSet.{u}}
    (hv : ∀ i, Represented A k (fun w j => v w j i)) :
    Represented A k (fun w j => e.eval (v w j)) := by
  induction e generalizing ι with
  | var i => exact hv i
  | upair _ _ hr hs => exact (hr hk hv).upair (hs hk hv) h hk
  | diff _ _ hr hs => exact (hr hk hv).diff (hs hk hv) h hk
  | comp r args hr hargs =>
    exact hr hk (v := fun w j i => (args i).eval (v w j)) (fun i => hargs i hk hv)
  | @bUnion n r g hr hg =>
    let a := fun w j => r.eval (v w j)
    let b : (w : δ) → Extended a w → Fin (n + 1) → ZFSet.{u} :=
      fun w j => Fin.cons j.2.val (v w j.1)
    have ha : Represented A k a := hr hk hv
    have hb : ∀ i, Represented A (newKey k a) (fun w j => b w j i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact ha.expand h
      | succ i => exact (hv i).pull ha h hk
    refine ha.gather h hk (hg (newKey_injective hk a) hb) ?_
    intro w j x
    rw [RudExpr.mem_eval_bUnion]
    exact ⟨fun ⟨z, hz, hx⟩ => ⟨⟨z, hz⟩, hx⟩, fun ⟨z, hx⟩ => ⟨z.val, z.property, hx⟩⟩

theorem complete
    (h : ∀ (i : Fin 7) (x y : δ → ZFSet.{u}), A x → A y →
      A (fun w => (basisExpr i).eval ![x w, y w]))
    {n : ℕ} (e : RudExpr n) {a : δ → Fin n → ZFSet.{u}}
    (ha : ∀ i, A (fun w => a w i)) : A (fun w => e.eval (a w)) := by
  obtain ⟨j⟩ := e.hasVar
  let key : δ → PUnit.{u + 2} → ZFSet.{u} := fun w _ => a w j
  have hk : ∀ w, Function.Injective (key w) :=
    fun _ _ _ _ => Subsingleton.elim _ _
  have hi (i : Fin n) : Represented A key (fun w _ => a w i) := by
    refine ⟨_, h 0 _ _ (ha j) (ha i), ?_⟩
    intro w x y
    rw [show basisExpr 0 = initial from rfl, mem_initial]
    exact ⟨fun he => ⟨PUnit.unit, he⟩, fun ⟨_, he⟩ => he⟩
  obtain ⟨r, hr, er⟩ := represented_eval h e hk (v := fun w _ => a w) hi
  have he : (fun w => (basisExpr 1).eval ![r w, r w]) = (fun w => e.eval (a w)) := by
    funext w
    ext x
    rw [show basisExpr 1 = readout from rfl, mem_readout]
    constructor
    · rintro ⟨i, y, hy, hx⟩
      obtain ⟨_, _, rfl⟩ := (er w _ _).mp hy
      exact hx
    · intro hx
      exact ⟨_, _, (er w _ _).mpr ⟨PUnit.unit, rfl, rfl⟩, hx⟩
  rw [← he]
  exact h 1 r r hr hr

theorem rudClosed_iff {T : ZFSet.{u}} :
    RudClosed T ↔ ∀ (i : Fin 7) (x y : ZFSet.{u}),
      x ∈ T → y ∈ T → (basisExpr i).eval ![x, y] ∈ T := by
  constructor
  · intro h i x y hx hy
    apply h
    intro j
    cases j using Fin.cases with
    | zero => exact hx
    | succ j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact hy
  · intro h n e v hv
    exact complete (δ := Unit) (A := fun g => g () ∈ T)
      (fun i x y => h i (x ()) (y ())) e (a := fun _ => v) hv

end FamilyBasis

end

end OrdinalRecursion
