module

public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Condensation
public import Friedberg_Muchnik_Ordinal_Recursion.MatrixTest.RudMatrix

@[expose] public section

namespace OrdinalRecursion

open Order Ordinal ZFSet Hull

universe u
variable {β γ : Ordinal.{u}} {H : Set (Obj β)} {n : ℕ}

namespace MatrixTest

theorem map_args {α δ : Type*} (f : α → δ) (z x y : α) (a : Fin n → α) :
    (fun i => f (args z x y a i)) = args (f z) (f x) (f y) (fun i => f (a i)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  refine Fin.cases rfl (fun k => ?_) j
  exact Fin.cases rfl (fun _ => rfl) k

theorem collapse_test (h : Hull H) (e : RudExpr n) (b : Fin n → H) :
    (e.evalObj (fun i => (b i).val)).val ≠ ∅ ↔
      e.eval (fun i => collapse (b i)) ≠ ∅ := by
  have hb (i) := (b i).property
  have eq := h.collapse_empty_iff (x := ⟨_, h.basis.eval e hb⟩)
  rw [h.collapse_eval e hb] at eq
  exact not_congr eq.symm

theorem transfer (h : Hull H) (e : RudExpr (n + 3)) (a : Fin n → H) (x y : H) :
    Holds e (fun i => (a i).val) x.val y.val ↔
      ∃ z ∈ collapsed H, e.eval (args z (collapse x) (collapse y)
        (fun i => collapse (a i))) ≠ ∅ := by
  have agree (z : H) := collapse_test h e (args z x y a)
  simp only [map_args] at agree
  constructor
  · intro hp
    let b : Fin (n + 2) → Obj β := Fin.cons x.val (Fin.cons y.val (fun i => (a i).val))
    have hb (i) : b i ∈ H := by
      refine Fin.cases x.property (fun j => ?_) i
      exact Fin.cases y.property (fun k => (a k).property) j
    obtain ⟨w, hw, test⟩ := h.witness e b hb hp
    exact ⟨_, collapse_mem_range (H := H) ⟨w, hw⟩, (agree ⟨w, hw⟩).1 test⟩
  · rintro ⟨z, hz, test⟩
    obtain ⟨w, rfl⟩ := mem_range.mp hz
    exact ⟨w.val, (agree w).2 test⟩

theorem transfer_obj (h : Hull H) (e : RudExpr (n + 3)) (a : Fin n → H) (x y : H)
    (f : H → Obj γ) (v : ∀ w, (f w).val = collapse w) :
    Holds e (fun i => (a i).val) x.val y.val ↔
    ∃ z : Obj γ, z.val ∈ collapsed H ∧
      (e.evalObj (args z (f x) (f y) (fun i => f (a i)))).val ≠ ∅ := by
  rw [transfer h e a x y]
  simp only [RudExpr.evalObj, map_args, v]
  constructor
  · rintro ⟨z, hz, test⟩
    obtain ⟨w, rfl⟩ := mem_range.mp hz
    exact ⟨f w, (v w).symm ▸ hz, by rw [v]; exact test⟩
  · rintro ⟨z, hz, test⟩
    exact ⟨z.val, hz, test⟩

theorem collapse_forward (h : Hull H) (e : RudExpr (n + 3)) (a : Fin n → H) (x y : H)
    (f : H → Obj γ) (v : ∀ w, (f w).val = collapse w)
    (p : Holds e (fun i => (a i).val) x.val y.val) :
    Holds e (fun i => f (a i)) (f x) (f y) := by
  obtain ⟨z, _, hz⟩ := (transfer_obj h e a x y f v).mp p
  exact ⟨z, hz⟩

theorem collapse_iff (h : Hull H) (e : RudExpr (n + 3)) (a : Fin n → H) (x y : H)
    (f : H → Obj γ) (v : ∀ w, (f w).val = collapse w) (sur : Function.Surjective f) :
    Holds e (fun i => (a i).val) x.val y.val ↔ Holds e (fun i => f (a i)) (f x) (f y) := by
  refine ⟨collapse_forward h e a x y f v, fun p => (transfer_obj h e a x y f v).mpr ?_⟩
  obtain ⟨z, hz⟩ := p
  obtain ⟨w, rfl⟩ := sur z
  exact ⟨f w, by rw [v]; exact collapse_mem_range w, hz⟩

end MatrixTest

end OrdinalRecursion
