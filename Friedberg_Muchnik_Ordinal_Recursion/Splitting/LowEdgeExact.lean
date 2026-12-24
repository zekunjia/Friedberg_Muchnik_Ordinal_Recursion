module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowEdgeReports

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Report.LowEdge

open High Eval Schedule LowLong LowPriority

variable {h : IsSuccLimit β} (d : Blocks h (kappa β)) (l : sigmaOneCof β < projectum β)
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {B A X Y Z : Γ → Obj β}
  {b x n r : Obj β} {V R E I : Obj β → Obj β → Prop}

theorem exact_vote (p : Exact d V R E I b) (v : LowLong.Permitted (rules d l) V)
    (e : fst x = fst b) (c : Edge.Code d x) (a t : Obj β)
    (m : Mem a (pred d x)) (ct : Cut (kappa β) t) :
    Vote d b a t ↔ V a t := by
  obtain ⟨va, l⟩ := (earlier d).mp m
  rcases l with q|⟨q, y⟩
  · exact p.votes _ _ va (e ▸ q) ct
  have no : ¬ Mem (fst a) (fst b) := by rw [q, e]; exact ZFSet.mem_irrefl _
  refine iff_of_false (fun w => no w.1) ?_
  intro w
  rcases (v a t w).2 with s|s
  · exact (Edge.exclusive d a false s).1 (y c).1
  · exact (Edge.exclusive d a true s).1 (y c).1

theorem exact_trigger (p : Exact d V R E I b) (v : LowLong.Permitted (rules d l) V)
    (e : fst x = fst b) (c : Edge.Code d x) (t : Cut (kappa β) n) :
    Trigger (basic d l) (Vote d b) (Error d b) x n ↔ Trigger (rules d l) V E x n := by
  have f := exact_vote d l p v e c
  unfold Trigger
  refine and_congr (forall_congr' fun a => forall_congr' fun m =>
    forall_congr' fun u => forall_congr' fun y =>
      imp_congr (f a u m (t.of_mem y)) Iff.rfl) ?_
  refine or_congr (not_congr (forall_congr' fun a => forall_congr' fun m =>
    imp_congr (f a _ m t) Iff.rfl)) ?_
  exact p.errors _ _ (e ▸ c.2) t

theorem exact_report (p : Exact d V R E I b) (v : LowLong.Permitted (rules d l) V)
    (e : fst x = fst b) (c : Edge.Code d x) :
    Reported (basic d l) (Vote d b) (Error d b) (Index d b) x n ↔
      Reported (rules d l) V E I x n := by
  unfold Reported
  refine exists_congr fun t => and_congr_right fun a => exists_congr fun m =>
    and_congr_right fun u => and_congr_right fun _ => ?_
  exact and_congr (p.indices _ _ a u) (exact_trigger d l p v e c a)

theorem exact_earlier (p : Exact d V R E I b) (v : LowLong.Permitted (rules d l) V)
    (a : Accurate (rules d l) V R E I) (m : (rules d l).Before x b) (t : Cut (kappa β) n) :
    (Vote d b x n ↔ V x n) ∧ (Harm d l b x n ↔ R x n) := by
  obtain ⟨vx, l₁⟩ := (earlier d).mp m.1
  rcases l₁ with q|⟨q, _⟩
  · have ne : fst x ≠ fst b := by
      intro e
      exact ZFSet.mem_irrefl _ (show Mem (fst b) (fst b) from e ▸ q)
    rw [Harm, and_iff_right q, or_iff_left (fun u => ne u.1)]
    exact ⟨p.votes _ _ vx q t, p.harms _ _ vx q t⟩
  have c : Edge.Code d x := by
    by_contra no
    exact m.2 ((earlier d).mpr ⟨p.valid, .inr ⟨q.symm, fun e => (no e).elim⟩⟩)
  have no : ¬ Mem (fst x) (fst b) := by rw [q]; exact ZFSet.mem_irrefl _
  rw [Harm, or_iff_right (fun y => no y.1), and_iff_right q,
    exact_report d l p v q c, ← a _ _ vx c vx.1 t]
  refine ⟨iff_of_false (fun u => no u.1) ?_, Iff.rfl⟩
  intro w
  rcases (v x n w).2 with s|s
  · exact (Edge.exclusive d x false s).1 c
  · exact (Edge.exclusive d x true s).1 c

theorem complete : LowLong.Complete (rules d l) := by
  constructor
  · intro j cj V v p
    obtain ⟨r, e, k, t, _⟩ := exact_point d false false j cj v v v v
    have q := t rfl
    exact ⟨r, e.valid, q, k, exact_vote d l e p rfl q⟩
  · intro s j cj V R E I v r e i p a
    obtain ⟨b, g, k, _, t⟩ := exact_point d true s j cj v r e i
    exact ⟨b, g.valid, t rfl, k, fun _ _ m u => exact_earlier d l g p a m u⟩

end Report.LowEdge
end OrdinalRecursion.Splitting
