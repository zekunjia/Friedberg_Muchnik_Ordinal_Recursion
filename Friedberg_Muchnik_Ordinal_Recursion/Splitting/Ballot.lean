module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LabelVotes

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Report

open High Eval

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d e f : Γ → Obj β}
  {W A U m t x y z : Obj β}

variable {h : IsSuccLimit β}

structure Ballot (h : IsSuccLimit β) extends OrderData h where
  extra : Obj β
  Turn : Obj β → Obj β → Prop
  bounded_turn : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {b n : Γ → Obj β},
    Simple v b → Simple v n → Bounded Mem v (fun w => Turn (b w) (n w))
  cofinal : ∀ b, Valid b → ∀ n, Cut (kappa β) n →
    ∃ u, Cut (kappa β) u ∧ Mem n u ∧ Turn b u

variable (L : Ballot h) (V E : Obj β → Obj β → Prop)

def Flag (i : Bool) (r n : Obj β) :=
  L.off i n (fun a => V a n) r ∨
    (i = false ∧ ¬ L.off true n (fun a => V a n) r ∧ E (L.key r) n)

def Forecast (i : Bool) (r n : Obj β) :=
  ∃ t, Cut (kappa β) t ∧ ¬ Mem t n ∧ Flag L V E i r t ∧
    ∀ u, Mem u t → ¬ Flag L V E false r u ∧ ¬ Flag L V E true r u

def Permitted :=
  ∀ a n, V a n → L.Turn a n ∧ (L.Side false a ∨ L.Side true a)

structure Complete (L : Ballot h) : Prop where
  correct_code : ∀ j, Cut (theta β) j → ∀ V, StrictGraph Mem V → Permitted L V →
    ∃ r, L.Valid r ∧ L.Code r ∧ L.key r = j ∧
      ∀ a n, Mem a (L.pred r) → Cut (kappa β) n → (L.Vote r a n ↔ V a n)
  correct_diag : ∀ s j, Cut (theta β) j → ∀ V R E, StrictGraph Mem V → StrictGraph Mem R →
    StrictGraph Mem E → Permitted L V → (∀ r n, R r n → L.Code r) →
    (∀ r n, L.Valid r → L.Code r → Mem r L.extra → Cut (kappa β) n →
      (R r n ↔ Forecast L V E s r n)) →
    ∃ b, L.Valid b ∧ L.Side s b ∧ L.key b = j ∧ ∀ a n, Mem a (L.pred b) →
      Cut (kappa β) n → L.Turn b n → (L.Vote b a n ↔ V a n) ∧ (L.Harm b a n ↔ R a n)

variable {V E : Obj β → Obj β → Prop}

theorem off_iff {V V' : Obj β → Prop} {i : Bool} {r n : Obj β}
    (cr : L.Valid r) (p : ∀ a, Mem a (L.pred r) → (V a ↔ V' a)) :
    L.off i n V r ↔ L.off i n V' r := by
  unfold OrderData.off
  refine exists_congr fun a => and_congr_right fun m => and_congr ?_ ?_
  · refine forall_congr' fun x => forall_congr' fun y => ?_
    rw [p x (L.trans _ _ _ cr y m)]
  · rw [p _ m]

theorem forecast_iff {V' E' : Obj β → Obj β → Prop} {i : Bool} {r n : Obj β}
    (cr : L.Valid r) (p : ∀ a t, Mem a (L.pred r) → Cut (kappa β) t → (V a t ↔ V' a t))
    (e : ∀ t, Cut (kappa β) t → (E (L.key r) t ↔ E' (L.key r) t)) :
    Forecast L V E i r n ↔ Forecast L V' E' i r n := by
  have f (j) (t) (c : Cut (kappa β) t) : Flag L V E j r t ↔ Flag L V' E' j r t := by
    have x (k) := off_iff L (V := fun a => V a t) (V' := fun a => V' a t)
      (i := k) (n := t) cr (fun a h => p a t h c)
    rw [Flag, Flag, x j, x true, e _ c]
  unfold Forecast
  refine exists_congr fun t => and_congr_right fun m => and_congr_right fun _ =>
    and_congr (f _ _ m) (forall_congr' fun u => forall_congr' fun l => ?_)
  rw [f false u (m.of_mem l), f true u (m.of_mem l)]

private theorem equiv_bounded {p q : Γ → Prop} (x : Bounded Mem v p) (y : Bounded Mem v q) :
    Bounded Mem v (fun w => p w ↔ q w) :=
  ((x.implies y).conj (y.implies x)).congr fun _ => iff_def.symm

variable {P Q : Γ → Obj β → Obj β → Prop}

def Test (v : Scope Γ (Obj β)) (P : Γ → Obj β → Obj β → Prop) :=
  Bounded Mem (Bind (Bind v)) (fun w => P w.1.1 w.1.2 w.2)

theorem Test.lift (p : Test v P) : Test (Bind v) (fun w => P w.1) := by
  have s : Subst v (Bind v) Prod.fst := fun h => .var (.prev h)
  exact Bounded.subst p (Subst.bind (Subst.bind s))

theorem Test.run (p : Test v P) (x : Simple v a) (y : Simple v b) :
    Bounded Mem v (fun w => P w (a w) (b w)) := by
  refine Bounded.subst_simple p (f := fun w => ((w, a w), b w)) ?_
  intro g t
  cases t with
  | last => exact y
  | prev m =>
    cases m with
    | last => exact x
    | prev q => exact (Term.var q).simple

theorem bounded_flag (i : Bool) (p : Test v P) (q : Test v Q)
    (r : Simple v a) (n : Simple v b) :
    Bounded Mem v (fun w => Flag L (P w) (Q w) i (a w) (b w)) := by
  have z : Bounded Mem v (fun _ => i = false) := by
    cases i
    · exact (n.eq n).congr fun _ => iff_of_true rfl rfl
    · exact (n.eq n).neg.congr fun _ => iff_of_false (not_not.mpr rfl) (by decide)
  have t := (Term.last (v := v)).simple
  have u := equiv_bounded (L.vote_bounded r.lift t n.lift) (p.lift.run t n.lift)
  have f := (L.simple_pred t).ball (equiv_bounded
    (L.vote_bounded r.lift.lift Term.last.simple n.lift.lift)
    (p.lift.lift.run Term.last.simple n.lift.lift))
  have o := fun s => (L.simple_pred r).bex (f.conj (u.neg.conj (L.bounded_hit s n.lift r.lift t)))
  exact (o i).disj (z.conj ((o true).neg.conj (q.run (L.simple_key r) n)))

theorem bounded_forecast (k : kappa β < β) (i : Bool) (p : Test v P) (q : Test v Q)
    (r : Simple v a) (n : Simple v b) :
    Bounded Mem v (fun w => Forecast L (P w) (Q w) i (a w) (b w)) := by
  have t := (Term.last (v := v)).simple
  have f (j) := bounded_flag L j p.lift.lift q.lift.lift r.lift.lift Term.last.simple
  have m := t.ball ((f false).neg.conj (f true).neg)
  exact (Term.param (point h k)).simple.bex ((t.mem n.lift).neg.conj
    ((bounded_flag L i p.lift q.lift r.lift t).conj m))

noncomputable def OrderedLabels.ballot (l : OrderedLabels h) : Ballot h where
  toOrderData := l.toOrderData
  extra := (ops h).empty
  Turn := fun _ _ => True
  bounded_turn := fun a _ => (a.eq a).congr fun _ => iff_true_intro rfl
  cofinal := by
    intro _ _ n c
    obtain ⟨i, t, rfl⟩ := (cut_iff h ((kappa_spec h).1.trans (projectum_le h)) _).mp c
    have u := (kappa_limit h).succ_lt t
    have y := u.trans_le ((kappa_spec h).1.trans (projectum_le h))
    exact ⟨point h y, (cut_point h _).mpr u, (point_mem h _ _).mpr (lt_succ _), trivial⟩

theorem OrderedLabels.complete (l : OrderedLabels h) : Complete l.ballot where
  correct_code := fun j c V v _ => l.correct_code j c V v
  correct_diag := by
    intro s j c V R _ v r _ _ _ _
    obtain ⟨b, y, a, t, d⟩ := l.correct_diag s j c V R v r
    exact ⟨b, y, a, t, fun a n m p _ => d a n m p⟩

end Report
end OrdinalRecursion.Splitting
