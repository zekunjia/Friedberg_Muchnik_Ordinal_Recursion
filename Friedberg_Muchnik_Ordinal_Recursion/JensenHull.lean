module

public import Friedberg_Muchnik_Ordinal_Recursion.JensenGenerator
public import Friedberg_Muchnik_Ordinal_Recursion.Universal

namespace OrdinalRecursion

@[expose] public section

universe u

open ZFSet

variable {β : Ordinal.{u}} {H : Set (Obj β)}

def BasisClosed (H : Set (Obj β)) : Prop :=
  ∀ (i : Fin 7) (x y : Obj β), x ∈ H → y ∈ H →
    (FamilyBasis.F i).evalObj ![x, y] ∈ H

theorem BasisClosed.eval {n : ℕ} (h : BasisClosed H) (e : RudExpr n)
    {a : Fin n → Obj β} (ha : ∀ i, a i ∈ H) : e.evalObj a ∈ H :=
  FamilyBasis.complete_obj (δ := Unit) (A := fun g => g () ∈ H)
    (fun i x y => h i (x ()) (y ())) e (a := fun _ => a) ha

def ReflectsWitnesses (H : Set (Obj β)) : Prop :=
  ∀ ⦃n : ℕ⦄ (e : RudExpr (n + 1)) (a : Fin n → Obj β), (∀ i, a i ∈ H) →
    (∃ y : Obj β, (e.evalObj (Fin.cons y a)).val ≠ ∅) →
      ∃ y ∈ H, (e.evalObj (Fin.cons y a)).val ≠ ∅

structure Hull (H : Set (Obj β)) : Prop where
  nonempty : H.Nonempty
  basis : BasisClosed H
  witness : ReflectsWitnesses H

namespace RudExpr

variable {n : ℕ} {e a b : RudExpr n} {v : Fin n → ZFSet.{u}}

theorem eval_ifMem_ne : (ifMem a b e).eval v ≠ ∅ ↔ a.eval v ∈ b.eval v ∧ e.eval v ≠ ∅ := by
  simp only [ne_eq, eq_empty, mem_ifMem, not_forall, not_not]
  exact exists_and_left

theorem eval_sing_ne (a : RudExpr n) (v : Fin n → ZFSet.{u}) : a.sing.eval v ≠ ∅ := by
  rw [eval_sing, ne_eq, eq_empty]
  exact fun hn => hn _ (mem_singleton.mpr rfl)

theorem eval_ifEq_ne : (ifEq a b e).eval v ≠ ∅ ↔ a.eval v = b.eval v ∧ e.eval v ≠ ∅ := by
  rw [ifEq, eval_ifMem_ne, eval_sing, mem_singleton]

theorem eval_ifEmpty_ne : (ifEmpty a e).eval v ≠ ∅ ↔ a.eval v = ∅ ∧ e.eval v ≠ ∅ := by
  rw [ne_eq, eq_empty]
  simp only [mem_ifEmpty, not_forall, not_not]
  rw [exists_and_left, ne_eq, eq_empty (e.eval v)]
  simp

end RudExpr

namespace Hull

variable {x y : Obj β} (h : Hull H)

theorem pick_member (h : Hull H) (hx : x ∈ H) (hne : x.val ≠ ∅) :
    ∃ y ∈ H, Mem y x := by
  let e : RudExpr 2 := .ifMem (.var 0) (.var 1) (.sing (.var 0))
  have he (y : Obj β) : (e.evalObj (Fin.cons y ![x])).val ≠ ∅ ↔ Mem y x := by
    rw [RudExpr.evalObj]
    exact RudExpr.eval_ifMem_ne.trans (and_iff_left (RudExpr.eval_sing_ne _ _))
  rw [ne_eq, eq_empty] at hne
  push Not at hne
  obtain ⟨z, hz⟩ := hne
  have ha : ∀ i, ![x] i ∈ H := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hx
  obtain ⟨y, hy, hy'⟩ := h.witness e ![x] ha
    ⟨objOfMem (y := x) hz, (he _).mpr hz⟩
  exact ⟨y, hy, (he y).mp hy'⟩

theorem diff_mem (h : Hull H) (hx : x ∈ H) (hy : y ∈ H) :
    ∃ z ∈ H, z.val = x.val \ y.val := by
  let e : RudExpr 2 := .diff (.var 0) (.var 1)
  refine ⟨e.evalObj ![x, y], h.basis.eval e ?_, rfl⟩
  intro i
  cases i using Fin.cases with
  | zero => exact hx
  | succ i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hy

theorem subset_of_internal (h : Hull H) (hx : x ∈ H) (hy : y ∈ H)
    (hs : ∀ z ∈ H, Mem z x → Mem z y) : x.val ⊆ y.val := by
  obtain ⟨d, hd, he⟩ := h.diff_mem hx hy
  intro z hz
  by_contra hn
  have hm : z ∈ d.val := he.symm ▸ mem_sdiff.mpr ⟨hz, hn⟩
  obtain ⟨t, ht, htd⟩ := h.pick_member hd (fun he => notMem_empty z (he ▸ hm))
  change t.val ∈ d.val at htd
  rw [he, mem_sdiff] at htd
  exact htd.2 (hs t ht htd.1)

theorem ext (h : Hull H) {x y : H}
    (he : ∀ z : H, Mem z.val x.val ↔ Mem z.val y.val) : x = y := by
  apply Subtype.ext
  apply Subtype.ext
  exact le_antisymm
    (h.subset_of_internal x.property y.property (fun z hz => (he ⟨z, hz⟩).mp))
    (h.subset_of_internal y.property x.property (fun z hz => (he ⟨z, hz⟩).mpr))

noncomputable def collapse (x : H) : ZFSet.{u} :=
  ZFSet.range fun y : {y : H // Mem y.val x.val} => collapse y.val
termination_by x.val.val.rank
decreasing_by exact rank_lt_of_mem y.property

theorem mem_collapse {x : H} {z : ZFSet.{u}} :
    z ∈ collapse x ↔ ∃ y : H, Mem y.val x.val ∧ collapse y = z := by
  rw [collapse, mem_range]
  exact ⟨fun ⟨y, he⟩ => ⟨y.val, y.property, he⟩,
    fun ⟨y, hy, he⟩ => ⟨⟨y, hy⟩, he⟩⟩

theorem collapse_mem {x y : H} (hx : Mem x.val y.val) : collapse x ∈ collapse y :=
  mem_collapse.mpr ⟨x, hx, rfl⟩

theorem collapse_injective (h : Hull H) : Function.Injective (@collapse _ H) := by
  intro x y he
  induction x using WellFounded.induction
      (InvImage.wf (fun x : H => x.val.val) ZFSet.mem_wf) generalizing y with
  | h x ih =>
    apply h.ext
    intro z
    constructor
    · intro hz
      have hm := collapse_mem (x := z) (y := x) hz
      rw [he] at hm
      obtain ⟨w, hw, hw'⟩ := mem_collapse.mp hm
      exact (ih z hz hw'.symm).symm ▸ hw
    · intro hz
      have hm := collapse_mem (x := z) (y := y) hz
      rw [← he] at hm
      obtain ⟨w, hw, hw'⟩ := mem_collapse.mp hm
      exact ih w hw hw' ▸ hw

theorem collapse_mem_iff (h : Hull H) {x y : H} :
    collapse x ∈ collapse y ↔ Mem x.val y.val := by
  refine ⟨fun hx => ?_, collapse_mem⟩
  obtain ⟨w, hw, he⟩ := mem_collapse.mp hx
  exact h.collapse_injective he ▸ hw

variable {n : ℕ}

private theorem union_witness (h : Hull H) (r : RudExpr n) (g : RudExpr (n + 1))
    {a : Fin n → Obj β} (ha : ∀ i, a i ∈ H) (hy : y ∈ H)
    (hm : Mem y ((RudExpr.bUnion r g).evalObj a)) :
    ∃ t ∈ H, Mem t (r.evalObj a) ∧ Mem y (g.evalObj (Fin.cons t a)) := by
  let b : Fin (n + 1) → Obj β := Fin.cons y a
  let v : Fin (n + 1) → RudExpr (n + 2) :=
    Fin.cons (.var 0) (fun i => .var i.succ.succ)
  let e : RudExpr (n + 2) := .ifMem (.var 0) (.comp r (fun i => .var i.succ.succ))
    (.ifMem (.var 1) (.comp g v) (.sing (.var 0)))
  have he (t : Obj β) : (e.evalObj (Fin.cons t b)).val ≠ ∅ ↔
      Mem t (r.evalObj a) ∧ Mem y (g.evalObj (Fin.cons t a)) := by
    let w : Fin (n + 2) → Obj β := Fin.cons t b
    let z : Fin (n + 1) → Obj β := Fin.cons t a
    have hv : (fun i => (v i).eval (fun j => (w j).val)) = (fun i => (z i).val) := by
      funext i
      cases i using Fin.cases <;> simp [v, w, z, b, RudExpr.eval]
    change e.eval (fun i => (w i).val) ≠ ∅ ↔ _
    unfold e
    rw [RudExpr.eval_ifMem_ne, RudExpr.eval_ifMem_ne, and_iff_left
      (RudExpr.eval_sing_ne _ _), RudExpr.eval, RudExpr.eval, RudExpr.eval,
      RudExpr.eval, hv]
    simp only [w, b, z, RudExpr.eval, Fin.cons_succ, Fin.cons_zero, RudExpr.evalObj, Mem]
    rfl
  have hb (i : Fin (n + 1)) : b i ∈ H := by
    cases i using Fin.cases with
    | zero => exact hy
    | succ i => exact ha i
  obtain ⟨t, ht⟩ := RudExpr.mem_evalObj_bUnion.mp hm
  obtain ⟨s, hs, hs'⟩ := h.witness e b hb ⟨t, (he t).mpr ht⟩
  exact ⟨s, hs, (he s).mp hs'⟩

private theorem cons_mem {a : Fin n → Obj β} (ha : ∀ i, a i ∈ H) (hx : x ∈ H)
    (i : Fin (n + 1)) : (Fin.cons x a : Fin (n + 1) → Obj β) i ∈ H := by
  cases i using Fin.cases with
  | zero => exact hx
  | succ i => exact ha i

private theorem collapse_cons {a : Fin n → Obj β} (ha : ∀ i, a i ∈ H) (hx : x ∈ H) :
    (fun i => collapse (H := H) ⟨_, cons_mem ha hx i⟩) =
      Fin.cons (collapse (H := H) ⟨x, hx⟩) (fun i => collapse (H := H) ⟨a i, ha i⟩) := by
  funext i
  cases i using Fin.cases <;> simp

theorem collapse_eval (h : Hull H) (e : RudExpr n) {a : Fin n → Obj β} (ha : ∀ i, a i ∈ H) :
    collapse (H := H) ⟨_, h.basis.eval e ha⟩ =
      e.eval (fun i => collapse (H := H) ⟨a i, ha i⟩) := by
  induction e with
  | var i => rfl
  | upair r s hr hs =>
    rw [RudExpr.eval, ← hr ha, ← hs ha]
    ext u
    rw [mem_collapse, mem_pair]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases RudExpr.mem_evalObj_upair.mp hz with hz | hz
      · exact .inl (congrArg collapse (Subtype.ext hz))
      · exact .inr (congrArg collapse (Subtype.ext hz))
    · rintro (rfl | rfl)
      · exact ⟨⟨_, h.basis.eval r ha⟩, RudExpr.mem_evalObj_upair.mpr (.inl rfl), rfl⟩
      · exact ⟨⟨_, h.basis.eval s ha⟩, RudExpr.mem_evalObj_upair.mpr (.inr rfl), rfl⟩
  | diff r s hr hs =>
    rw [RudExpr.eval, ← hr ha, ← hs ha]
    ext u
    rw [mem_collapse, mem_sdiff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hr', hs'⟩ := RudExpr.mem_evalObj_diff.mp hz
      exact ⟨collapse_mem hr', fun h' => hs' (h.collapse_mem_iff.mp h')⟩
    · rintro ⟨hu, hu'⟩
      obtain ⟨z, hz, rfl⟩ := mem_collapse.mp hu
      exact ⟨z, RudExpr.mem_evalObj_diff.mpr ⟨hz, fun hy => hu' (collapse_mem hy)⟩, rfl⟩
  | comp r args hr hargs =>
    let b := fun i => (args i).evalObj a
    have hb : ∀ i, b i ∈ H := fun i => h.basis.eval (args i) ha
    refine (hr hb).trans ?_
    rw [RudExpr.eval]
    exact congrArg r.eval (funext fun i => hargs i ha)
  | bUnion r g hr hg =>
    ext u
    rw [mem_collapse, RudExpr.mem_eval_bUnion, ← hr ha]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, ht, htr, htz⟩ := h.union_witness r g ha z.property hz
      refine ⟨collapse (H := H) ⟨t, ht⟩, collapse_mem htr, ?_⟩
      rw [← collapse_cons ha ht, ← hg (cons_mem ha ht)]
      exact collapse_mem htz
    · rintro ⟨t, ht, hu⟩
      obtain ⟨z, hz, rfl⟩ := mem_collapse.mp ht
      rw [← collapse_cons ha z.property, ← hg (cons_mem ha z.property)] at hu
      obtain ⟨w, hw, rfl⟩ := mem_collapse.mp hu
      exact ⟨w, RudExpr.mem_evalObj_bUnion.mpr ⟨z.val, hz, hw⟩, rfl⟩

end Hull

end

end OrdinalRecursion
