module

public import Friedberg_Muchnik_Ordinal_Recursion.AllocationResponses

namespace OrdinalRecursion.Allocation.Plan

@[expose] public section

universe u v w x

variable {α : Type u} {T : Type v} {Q : Type w} {P : Type x}
  (a : Plan α T Q P)

def withLabels (F : T → Q → α → Prop) : Plan α T Q P :=
  {a with announced := fun s q y v => s = v ∧ F v q y}

theorem released_withLabels (F : T → Q → α → Prop) (q : Q) (y : α) (v : T) :
    (a.withLabels F).released q y v ↔ F v q y :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨v, rfl, h⟩⟩

variable [LinearOrder T] [LinearOrder P] [WellFoundedLT P] [WellFoundedLT T]

omit [LinearOrder P] [WellFoundedLT P] [WellFoundedLT T] in
theorem cleared_withLabels (F : T → Q → α → Prop) (t : T) (q : Q) (y : α) :
    (a.withLabels F).cleared t q y ↔ ∃ v, v < t ∧ F v q y :=
  ⟨fun ⟨v, hv, _, _, _, h⟩ => ⟨v, hv, h⟩, fun ⟨v, hv, h⟩ => ⟨v, hv, v, hv.le, rfl, h⟩⟩

theorem run_congr {F G : T → Q → α → Prop} (t : T) (h : ∀ v, v < t → F v = G v) :
    (a.withLabels F).run t = (a.withLabels G).run t := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    have hpast : (fun s (_ : s < t) => (a.withLabels F).run s) =
        (fun s (_ : s < t) => (a.withLabels G).run s) :=
      funext fun s => funext fun hs => ih s hs (fun v hv => h v (hv.trans hs))
    have hc : (a.withLabels F).cleared t = (a.withLabels G).cleared t := by
      funext q y
      apply propext
      rw [a.cleared_withLabels, a.cleared_withLabels]
      exact exists_congr fun v => and_congr_right fun hv => by rw [h v hv]
    let past := fun s (_ : s < t) => (a.withLabels G).run s
    have hl : (a.withLabels F).nextLive t past = (a.withLabels G).nextLive t past := by
      unfold nextLive
      rw [hc]
      rfl
    have ha : (a.withLabels F).allowed t past = (a.withLabels G).allowed t past := by
      unfold allowed
      rw [hl]
      rfl
    have hf : (a.withLabels F).fill t past = (a.withLabels G).fill t past := by
      unfold fill
      rw [ha]
      rfl
    rw [run_eq, run_eq, hpast]
    change (a.withLabels F).advance t past = (a.withLabels G).advance t past
    unfold advance
    rw [hl, hf]

variable (b : Program α T Q)
  (test : (q : Q) → b.Slot q → T → (α → Prop) → Prop)

def evaluated : Program α T Q :=
  { b with active := fun q j v => test q j v (a.live v (a.side q)) }

def slice (F : T → Q → α → Prop) (t : T) (q : Q) (y : α) : Prop :=
  ((a.withLabels F).evaluated b test).release q y t

theorem slice_congr {F G : T → Q → α → Prop} (t : T) (h : ∀ v, v < t → F v = G v) :
    a.slice b test F t = a.slice b test G t := by
  funext q y
  dsimp only [slice, Program.release, evaluated]
  have he : (a.withLabels F).live t = (a.withLabels G).live t :=
    congrArg Stage.live (a.run_congr t h)
  rw [he]
  rfl

def releaseStep (t : T) (past : ∀ s, s < t → Q → α → Prop) : Q → α → Prop :=
  a.slice b test (fun s => if hs : s < t then past s hs else fun _ _ => False) t

noncomputable def labels : T → Q → α → Prop :=
  WellFoundedLT.fix (motive := fun _ => Q → α → Prop) (a.releaseStep b test)

theorem labels_eq (t : T) :
    a.labels b test t = a.slice b test (a.labels b test) t := by
  have he : a.labels b test t = a.releaseStep b test t (fun s _ => a.labels b test s) :=
    WellFoundedLT.fix_eq (motive := fun _ => Q → α → Prop) (a.releaseStep b test) t
  rw [he]
  apply a.slice_congr
  intro v hv
  exact dite_eq_left hv

noncomputable def realize : Plan α T Q P := a.withLabels (a.labels b test)

theorem realize_implements :
    (a.realize b test).implements ((a.realize b test).evaluated b test) := by
  intro q y v
  unfold realize
  rw [a.released_withLabels, a.labels_eq b test v]
  rfl

theorem labels_unique {F : T → Q → α → Prop}
    (h : (a.withLabels F).implements ((a.withLabels F).evaluated b test)) :
    F = a.labels b test := by
  funext t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    have he : F t = a.slice b test F t := by
      funext q y
      exact propext ((a.released_withLabels F q y t).symm.trans (h q y t))
    exact he.trans ((a.slice_congr b test t ih).trans (a.labels_eq b test t).symm)

end

end OrdinalRecursion.Allocation.Plan
