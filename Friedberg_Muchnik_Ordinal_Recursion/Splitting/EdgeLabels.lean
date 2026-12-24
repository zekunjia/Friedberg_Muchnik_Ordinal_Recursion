module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.EdgeBallot

namespace OrdinalRecursion.Splitting.Report.Edge

@[expose] public section

open Ordinal Order Pairing High Outer

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β}
  (d : Blocks h (kappa β)) {x y z b m j n r : Obj β} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {X Y Z : Γ → Obj β}

variable {V R E : Obj β → Obj β → Prop} {i : Bool}

theorem local_iff (s : Side d i b) :
    (Local d false b x n ∨ Local d true b x n) ↔
      Forecast (ballot d) (Vote d b) (Error d b) i x n := by
  have u := (exclusive d _ _ s).2
  cases i
  · exact ⟨fun p => (p.resolve_right (fun q => u q.1)).2, fun p => .inl ⟨s, p⟩⟩
  · exact ⟨fun p => (p.resolve_left (fun q => u q.1)).2, fun p => .inr ⟨s, p⟩⟩

theorem exact_harm (p : Exact d V R E b) (v : Permitted (ballot d) V)
    (s : Side d i b) (code : ∀ r n, R r n → Code d r)
    (identify : ∀ r n, d.Valid r → Code d r → Mem r d.box → Cut (kappa β) n →
      (R r n ↔ Forecast (ballot d) V E i r n))
    (m : Mem x (pred d b)) (c : Cut (kappa β) n) : Harm d b x n ↔ R x n := by
  obtain ⟨vx, l⟩ := (earlier d).mp m
  rcases l with q|⟨q, _⟩
  · have ne : fst x ≠ fst b := by
      intro e
      exact ZFSet.mem_irrefl _ (show Mem (fst b) (fst b) from e ▸ q)
    rw [Harm, and_iff_right q, or_iff_left (fun u => ne u.1)]
    exact p.harms _ _ vx q c
  have no : ¬ Mem (fst x) (fst b) := by rw [q]; exact ZFSet.mem_irrefl _
  rw [Harm, or_iff_right (fun w => no w.1), and_iff_right q, local_iff d s]
  have f (t : Code d x) : Forecast (ballot d) (Vote d b) (Error d b) i x n ↔ R x n := by
    rw [identify x n vx t vx.1 c]
    apply forecast_iff _ vx (exact_previous d p v q t)
    exact fun u cu => p.errors _ _ (q ▸ t.2) cu
  exact ⟨fun t => (f t.1).mp t.2, fun r => ⟨code x n r, (f (code x n r)).mpr r⟩⟩

theorem complete : Complete (ballot d) := by
  constructor
  · intro j cj V v p
    obtain ⟨r, e, k, t, _⟩ := exact_point d false false j cj v v v
    have q := t rfl
    exact ⟨r, e.valid, q, k, exact_previous d e p rfl q⟩
  · intro s j cj V R E v r e p c f
    obtain ⟨b, g, k, _, t⟩ := exact_point d true s j cj v r e
    have q := t rfl
    refine ⟨b, g.valid, q, k, ?_⟩
    intro x n m cn u
    exact ⟨exact_scheduled d g p m cn u, exact_harm d g p q c f m cn⟩

end
end OrdinalRecursion.Splitting.Report.Edge

namespace OrdinalRecursion.Splitting.Report

@[expose] public section

open Order Ordinal

universe u

theorem edge_labels {β : Ordinal.{u}} (h : IsSuccLimit β)
    (a : SuccessorData β (theta β) (kappa β)) : ∃ L : Ballot h, Complete L := by
  obtain ⟨d⟩ := Blocks.exists_blocks h a le_rfl
  exact ⟨Edge.ballot d, Edge.complete d⟩

end
end OrdinalRecursion.Splitting.Report
