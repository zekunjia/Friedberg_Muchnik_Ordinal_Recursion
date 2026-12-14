module

public import Friedberg_Muchnik_Ordinal_Recursion.ComparisonStages
public import Friedberg_Muchnik_Ordinal_Recursion.Certificates

namespace OrdinalRecursion.Comparison

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β : Ordinal.{u}} {F W δ U V x k : Obj β} {B : Obj β → Prop}

def imageCode : RudExpr 2 :=
  .overPairs (.var 0) (.ifMem (.var 1) (.var 3) (.sing (.var 0)))

noncomputable def image (F W : Obj β) : Obj β := imageCode.evalObj ![F, W]

noncomputable def outside (δ W : Obj β) : Obj β :=
  (RudExpr.diff (.var 0) (.var 1)).evalObj ![δ, W]

theorem mem_image : Mem x (image F W) ↔ ∃ k, Mem k W ∧ RowAt F k x := by
  unfold Mem image
  simp only [imageCode, RudExpr.evalObj, RudExpr.mem_overPairs, RudExpr.mem_ifMem,
    RudExpr.eval_sing, mem_singleton]
  change (∃ k y, ZFSet.pair k y ∈ F.val ∧ k ∈ W.val ∧ x.val = y) ↔ _
  constructor
  · rintro ⟨a, _, r, m, rfl⟩
    refine ⟨objOfMem (y := W) m, m, ?_⟩
    rwa [RowAt, Mem, orderedObj_val]
  · rintro ⟨a, m, r⟩
    rw [RowAt, Mem, orderedObj_val] at r
    exact ⟨a.val, x.val, r, m, rfl⟩

theorem mem_outside : Mem k (outside δ W) ↔ Mem k δ ∧ ¬ Mem k W :=
  RudExpr.mem_evalObj_diff

def Check (F δ W U V : Obj β) : Prop :=
  U = image F W ∧ V = image F (outside δ W) ∧
    ∀ k, Mem k W → Mem k δ ∧ ∃ x, Mem x U ∧ RowAt F k x

theorem bounded_check {Γ : Type (u+1)} {v : Scope Γ (Obj β)} {f d w a b : Γ → Obj β}
    (hf : Term v f) (hd : Term v d) (hw : Term v w) (ha : Term v a) (hb : Term v b) :
    Bounded Mem v (fun t => Check (f t) (d t) (w t) (a t) (b t)) := by
  have rest := Eval.simple_binary (RudExpr.diff (.var 0) (.var 1)) hd.simple hw.simple
  have pos := Eval.simple_binary imageCode hf.simple hw.simple
  have neg := Eval.simple_binary imageCode hf.simple rest
  have k := Term.last (v := v)
  exact (ha.simple.eq pos).conj ((hb.simple.eq neg).conj
    (.ball hw (.conj (.mem .last hd.lift)
      (ha.lift.simple.bex (.rowAt hf.lift.lift k.lift .last)))))

theorem Check.trace (a : Check F δ W U V) (used : H Mem B U V) : Trace B F δ W := by
  obtain ⟨rfl, rfl, sub⟩ := a
  intro k
  constructor
  · intro m
    obtain ⟨md, x, hx, r⟩ := sub k m
    exact ⟨md, x, r, used.1 _ hx⟩
  · rintro ⟨md, x, r, b⟩
    by_contra nm
    exact used.2 _ (mem_image.mpr ⟨k, mem_outside.mpr ⟨md, nm⟩, r⟩) b

theorem Trace.check (t : Trace B F δ W) (single : ∀ k x y, RowAt F k x → RowAt F k y → x = y) :
    ∃ U V, Check F δ W U V ∧ H Mem B U V := by
  refine ⟨_, _, ⟨rfl, rfl, ?_⟩, ?_, ?_⟩
  · intro k m
    obtain ⟨md, x, r, _⟩ := (t k).mp m
    exact ⟨md, x, mem_image.mpr ⟨k, m, r⟩, r⟩
  · intro x hx
    obtain ⟨k, m, r⟩ := mem_image.mp hx
    obtain ⟨_, y, s, b⟩ := (t k).mp m
    rwa [single k x y r s]
  · intro x hx b
    obtain ⟨k, m, r⟩ := mem_image.mp hx
    obtain ⟨md, nm⟩ := mem_outside.mp m
    exact nm ((t k).mpr ⟨md, x, r, b⟩)

end

end OrdinalRecursion.Comparison
