module

public import Friedberg_Muchnik_Ordinal_Recursion.Decision.Matching
public import Friedberg_Muchnik_Ordinal_Recursion.Issue.Packets

namespace OrdinalRecursion.Issue

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β κ : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {z t H P R L V q y : Γ → Obj β}

def Kept (V R y t : Obj β) : Prop :=
  ∃ d, Mem d (seen V) ∧ ∃ q, Cut (projectum β) q ∧ Rank d q ∧
    RowAt (High.tripleTail V) q y ∧ ∀ s, Mem s t → ¬Mem (Eval.triple (token d) y s) R

def Survives (h : IsSuccLimit β) (κ : Ordinal.{u}) (t H R y : Obj β) : Prop :=
  Domain h κ y ∧ (∀ s, Mem s t → Mem y (High.field 1 (read H s))) ∧
    ((∀ b, Mem b t → ¬Layer h κ y b) ∨ ∃ s, Mem s t ∧ Kept (read H s) R y t)

def Blocked (t H q y : Obj β) : Prop :=
  ∃ s, Mem s t ∧ ∃ r, Cut (projectum β) r ∧
    (Mem r q ∨ r = q) ∧ RowAt (High.tripleTail (read H s)) r y

variable (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β)

def Allowed (z t H P L q y : Obj β) : Prop :=
  ¬Blocked t H q y ∧
  ∃ d, Mem d P ∧ Fresh t H P d ∧ High.field 3 d = fst z ∧ Rank d q ∧
    Pool h l hk (meet (High.field 4 d) L) (High.field 2 d) y

include h l in
theorem bounded_kept (hv : Simple v V) (hr : Term v R) (hy : Term v y) (ht : Term v t) :
    Bounded Mem v (fun w => Kept (V w) (R w) (y w) (t w)) := by
  have d := Term.last (v := v)
  have p := Term.last (v := Bind v)
  have atEdge := (p.simple_pair hy.lift.lift).mem
    (simple_snd (simple_snd hv.lift.lift))
  have atRelease := (Eval.simple_pair (simple_token d.lift.lift.simple)
    (Eval.simple_pair hy.lift.lift.lift.simple Term.last.simple)).mem hr.lift.lift.lift.simple
  exact (simple_fst hv).bex ((Term.param (point h (l.proper h))).simple.bex
    ((bounded_rank h l d.lift.simple p).conj (atEdge.conj (.ball ht.lift.lift atRelease.neg))))

include l hk in
theorem bounded_survives (ht : Term v t) (hh : Term v H) (hr : Term v R) (hy : Term v y) :
    Bounded Mem v (fun w => Survives h κ (t w) (H w) (R w) (y w)) := by
  have prev := simple_read hh.lift.simple Term.last.simple
  exact (bounded_domain h l hk hy).conj ((Bounded.ball ht
    ((simple_fst (simple_snd prev)).mem_term hy.lift)).conj
      ((Bounded.ball ht (bounded_layer h l hk hy.lift .last).neg).disj
        (ht.simple.bex (bounded_kept h l prev hr.lift hy.lift ht.lift))))

include h l in
theorem bounded_blocked (ht : Term v t) (hh : Term v H) (hq : Term v q) (hy : Term v y) :
    Bounded Mem v (fun w => Blocked (t w) (H w) (q w) (y w)) := by
  have prev := simple_read hh.lift.simple Term.last.simple
  exact ht.simple.bex ((Term.param (point h (l.proper h))).simple.bex
    (((Bounded.mem .last hq.lift.lift).disj (.eq .last hq.lift.lift)).conj
      ((Term.last.simple_pair hy.lift.lift).mem (simple_snd (simple_snd prev.lift)))))

theorem bounded_allowed (hz : Term v z) (ht : Term v t) (hh : Term v H)
    (hp : Term v P) (hl : Simple v L) (hq : Term v q) (hy : Term v y) :
    Bounded Mem v (fun w => Allowed h l hk (z w) (t w) (H w) (P w) (L w) (q w) (y w)) := by
  have d := Term.last (v := v)
  have pool := bounded_pool h l hk ((simple_field 4 d.simple).meet hl.lift)
    (simple_field 2 d.simple) hy.lift
  exact (bounded_blocked h l ht hh hq hy).neg.conj (hp.simple.bex
    ((bounded_fresh ht.lift hh.lift.simple hp.lift.simple d).conj
      (((simple_field 3 d.simple).eq (simple_fst hz.lift.simple)).conj
        ((bounded_rank h l d.simple hq.lift).conj pool))))

section Live

variable (a B C : Obj β)

noncomputable def nextLive : Obj β :=
  (Bounded.separate (p := Survives h κ a B C)
    (bounded_survives h l hk (.param a) (.param B) (.param C) (.coord 0))
    (point h (l.proper h))).choose

theorem mem_nextLive (x : Obj β) :
    Mem x (nextLive h l hk a B C) ↔ Survives h κ a B C x :=
  ((Bounded.separate (p := Survives h κ a B C)
    (bounded_survives h l hk (.param a) (.param B) (.param C) (.coord 0))
    (point h (l.proper h))).choose_spec x).trans
      (and_iff_right_of_imp (fun e => within h l hk e.1))

theorem simple_nextLive (ht : Term v t) (hh : Term v H) (hr : Term v R) :
    Simple v (fun w => nextLive h l hk (t w) (H w) (R w)) := by
  refine (Term.param (point h (l.proper h))).simple.of_filter
    (bounded_survives h l hk ht.lift hh.lift hr.lift .last) ?_
  exact fun _ _ => (mem_nextLive h l hk _ _ _ _).trans
    (and_iff_right_of_imp (fun e => within h l hk e.1)).symm

end Live

section Edges

noncomputable def square : Obj β :=
  ⟨ZFSet.prod (projectum β).toZFSet (projectum β).toZFSet,
    (S_rudClosed β).prod (point h (l.proper h)).property (point h (l.proper h)).property⟩

theorem square_iff (x y : Obj β) :
    Mem (Eval.pair x y) (square h l) ↔ Cut (projectum β) x ∧ Cut (projectum β) y := by
  change ZFSet.pair x.val y.val ∈ ZFSet.prod (projectum β).toZFSet (projectum β).toZFSet ↔ _
  exact pair_mem_prod

theorem bounded_pairAllowed (hz : Term v z) (ht : Term v t) (hh : Term v H)
    (hp : Term v P) (hl : Simple v L) (hy : Term v y) :
    Bounded Mem v (fun w =>
      Allowed h l hk (z w) (t w) (H w) (P w) (L w) (fst (y w)) (snd (y w))) := by
  have prev := bounded_allowed h l hk hz.lift.lift ht.lift.lift hh.lift.lift hp.lift.lift
    hl.lift.lift (Term.last (v := v)).lift .last
  refine prev.subst_simple (f := fun w => ((w, fst (y w)), snd (y w))) ?_
  intro _ g
  cases g with
  | last => exact simple_snd hy.simple
  | prev g =>
    cases g with
    | last => exact simple_fst hy.simple
    | prev g => exact (Term.var g).simple

variable (i a B C D : Obj β)

noncomputable def edges : Obj β :=
  (Bounded.separate (p := fun y => Allowed h l hk i a B C D (fst y) (snd y))
    (bounded_pairAllowed h l hk (.param i) (.param a) (.param B) (.param C) (Term.param D).simple
      (.coord 0)) (square h l)).choose

theorem mem_edges (x : Obj β) :
    Mem x (edges h l hk i a B C D) ↔
      Mem x (square h l) ∧ Allowed h l hk i a B C D (fst x) (snd x) :=
  (Bounded.separate (p := fun y => Allowed h l hk i a B C D (fst y) (snd y))
    (bounded_pairAllowed h l hk (.param i) (.param a) (.param B) (.param C) (Term.param D).simple
      (.coord 0)) (square h l)).choose_spec x

theorem edges_sub : Greedy.Edges (edges h l hk i a B C D) := by
  intro x m
  exact ((mem_edges h l hk _ _ _ _ _ (objOfMem (y := edges h l hk i a B C D) m)).mp m).1

theorem row_edges (x y : Obj β) :
    RowAt (edges h l hk i a B C D) x y ↔
      (Cut (projectum β) x ∧ Cut (projectum β) y) ∧ Allowed h l hk i a B C D x y := by
  rw [RowAt, mem_edges, square_iff, fst_pair, snd_pair]

theorem simple_edges (hz : Term v z) (ht : Term v t) (hh : Term v H)
    (hp : Term v P) (hl : Simple v L) :
    Simple v (fun w => edges h l hk (z w) (t w) (H w) (P w) (L w)) :=
  (Term.param (square h l)).simple.of_filter (bounded_pairAllowed h l hk hz.lift ht.lift
    hh.lift hp.lift hl.lift .last) (fun _ _ => mem_edges h l hk _ _ _ _ _ _)

end Edges

end

end OrdinalRecursion.Issue
