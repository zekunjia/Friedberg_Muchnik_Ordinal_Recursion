module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Protection

@[expose] public section

namespace OrdinalRecursion.Splitting.Avoid

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

open Grouping
variable {μ δ γ : Ordinal.{u}} {h : IsSuccLimit β} {R : ObjRel3 β}
  {A B : Obj β → Prop} {X : Bool → Obj β → Prop} {r : Records β}
  {b : Obj β → Obj β} {y : Bool → Obj β → Obj β} {u s t x : Obj β} {i : Bool}

variable {f : Obj β → Obj β}

theorem Stable.mem_eventual (z : Grouping.Stable h μ R f) (c : Cut μ u) :
    ∃ a < β, ∀ s, Cut β s → ¬ Cut a s → R u s (f u) := by
  obtain ⟨t, lt, g⟩ := z.eventual u c
  refine ⟨Order.succ t, h.succ_lt lt, fun s st no => ?_⟩
  obtain ⟨j, b, rfl⟩ := (cut_iff h le_rfl s).mp st
  exact g j b (lt_of_lt_of_le (lt_succ t) (le_of_not_gt fun l => no ((cut_point h _).mpr l)))

theorem pickup (h : IsSuccLimit β) {Q : Obj β} (p : PartialBound Q)
    {T : Obj β → Obj β → Prop} (n : Native2 Mem T) (d : ∀ e s, T e s → Cut β s) :
    ∃ a < β, ∀ e, Mem e Q → (∃ s, T e s) → ∃ t, Cut a t ∧ T e t := by
  obtain ⟨B, nb, sub, funs, ex⟩ := n.uniformize h
  obtain ⟨a, ha, j⟩ := p B nb (fun e _ => funs e)
  refine ⟨a, ha, fun e m k => ?_⟩
  obtain ⟨t, u⟩ := ex e k
  exact ⟨t, j e m t u (d _ _ (sub _ _ u)), sub _ _ u⟩

variable (g : Run h μ R A B X r b y)
include g

theorem Run.settled (z : Grouping.Stable h μ R f) (c : Cut μ u) (i : Bool) :
    ∃ a < β, ∀ e s N V, r i u e s N V → ¬ Cut a s → Mem e (f u) := by
  obtain ⟨a, ha, d⟩ := Stable.mem_eventual z c
  refine ⟨a, ha, fun e s N V q l => ?_⟩
  obtain ⟨st, _, ⟨Q, k, m⟩, _⟩ := g.action _ _ _ _ _ _ q
  exact ((z.total u c s st).unique k (d s st l)) ▸ m

theorem Run.miss (nr : ¬ Native1 Mem (fun x => ¬ B x)) (ha : δ < β)
    (ok : ∀ e s N V, r i u e s N V → ¬ Cut δ s → negative B N) :
    ∃ x, ¬ B x ∧ ∀ e s N V, r i u e s N V → ¬ Cut δ s → ¬ Mem x N := by
  let W := fun x => ∃ e s N V, r i u e s N V ∧ ¬ Cut δ s ∧ Mem x N
  have n : Native1 Mem W := by
    let v := coords (α := Obj β) 1
    have x := (@Term.coord (Obj β) 1 0).lift.lift.lift.lift
    have e := (Term.last (v := v)).lift.lift.lift
    have s := (Term.last (v := Bind v)).lift.lift
    have N := (Term.last (v := Bind (Bind v))).lift
    exact (((g.native i).apply (.param u) e s N .last).conj
      (.matrix (.conj (Bounded.cut h ha.le s).neg (.mem x N)))).ex.ex.ex.ex
  by_contra bad
  apply nr
  refine SigmaOne.congr n fun w => ?_
  constructor
  · rintro ⟨e, s, N, V, t, ns, m⟩
    exact ok e s N V t ns _ m
  · exact fun neg => Classical.byContradiction fun no => bad ⟨_, neg,
      fun e s N V t ns m => no ⟨e, s, N, V, t, ns, m⟩⟩

theorem Run.block_bound (z : Grouping.Stable h μ R f) (c : Cut μ u) (p : PartialBound (f u))
    (nr : ¬ Native1 Mem (fun x => ¬ B x)) (ha : δ < β)
    (ok : ∀ e s N V, r i u e s N V → ¬ Cut δ s → negative B N) :
    BoundedTimes (At r i u) := by
  obtain ⟨x, nx, no⟩ := g.miss nr ha ok
  obtain ⟨k, hk, mx⟩ := mem_fine h x
  obtain ⟨a, h₁, sh⟩ := g.settled z c i
  let d := max (max δ k) a
  have hd : d < β := max_lt (max_lt ha hk) h₁
  let T := fun e t => (∃ N V, r i u e t N V) ∧ ¬ Cut d t
  have n : Native2 Mem T := by
    have j (l : Fin 2) := (@Term.coord (Obj β) 2 l).lift.lift
    have N := (Term.last (v := coords (α := Obj β) 2)).lift
    exact (((g.native i).apply (.param u) (j 0) (j 1) N .last).ex.ex).conj
      (.matrix (Bounded.cut h hd.le (.coord 1)).neg)
  have cut (e t) (m : T e t) : Cut β t := by
    obtain ⟨⟨_, _, q⟩, _⟩ := m
    exact (g.action _ _ _ _ _ _ q).1
  have no_second (e s t) (v : T e s) (w : T e t) (st : Mem s t) : False := by
    have ns : ¬ Cut k s := fun b => v.2 (widen ((le_max_right δ k).trans (le_max_left _ a)) b)
    have nt : ¬ Cut δ t := fun b => w.2 (widen ((le_max_left δ k).trans (le_max_left _ a)) b)
    obtain ⟨N, V, q⟩ := w.1
    obtain ⟨l, lt, span, rfl⟩ := (g.action _ _ _ _ _ _ q).2.2.2.1
    have sl : Cut l s := (span s).mpr ⟨s, st, .inr rfl, v.1⟩
    have kl : k ≤ l := le_of_not_gt fun m => ns (widen m.le sl)
    exact no _ _ _ _ q nt (mem_remove.mpr ⟨C_mono kl mx, fun m =>
      nx (g.target.subset (cut e t w) m)⟩)
  have single (e) (_ : Mem e (f u)) (s t) (v : T e s) (w : T e t) : s = t := by
    rcases Tame.compare (cut e s v) (cut e t w) with m | m | m
    · exact (no_second e s t v w m).elim
    · exact m
    · exact (no_second e t s w v m).elim
  obtain ⟨j, hj, bd⟩ := p T n single
  refine ⟨max d j, max_lt hd hj, ?_⟩
  rintro t ⟨e, N, V, q⟩
  by_cases l : Cut d t
  · exact widen (le_max_left d j) l
  have v : T e t := ⟨⟨N, V, q⟩, l⟩
  exact widen (le_max_right d j)
    (bd e (sh _ _ _ _ q fun m => l (widen (le_max_right _ a) m)) t v (cut _ _ v))

omit g in
theorem common_later (h : IsSuccLimit β) (a : Cut β s) (b : Cut β t) :
    ∃ v, Cut β v ∧ Mem s v ∧ Mem t v := by
  obtain ⟨j, m, rfl⟩ := (cut_iff h le_rfl s).mp a
  obtain ⟨k, n, rfl⟩ := (cut_iff h le_rfl t).mp b
  have r := h.succ_lt (max_lt m n)
  exact ⟨point h r, (cut_point h _).mpr r, (point_mem h _ _).mpr
    ((le_max_left _ _).trans_lt (lt_succ _)), (point_mem h _ _).mpr
    ((le_max_right _ _).trans_lt (lt_succ _))⟩

theorem Run.bounded (hc : Collection β) (reg : RegularSet A)
    (z : Grouping.Stable h μ R f) (c : Cut μ u) (p : PartialBound (f u))
    (nr : ¬ Native1 Mem (fun x => ¬ B x)) (prior : BoundedTimes (Prior r i u)) :
    BoundedTimes (At r i u) := by
  obtain ⟨a, ha, live⟩ := g.protects hc reg i u prior
  obtain ⟨d, hd, sh⟩ := g.settled z c i
  let T := fun e s => (Cut β s ∧ Suspended r b y i u e s) ∧ ¬ Cut a s
  have n : Native2 Mem T :=
    SigmaOne.conj (g.suspended_native i u) (.matrix (Bounded.cut h ha.le (.coord 1)).neg)
  obtain ⟨k, hk, j⟩ := pickup h p n (fun _ _ w => w.1.1)
  refine g.block_bound z c p nr (max_lt (max_lt ha hd) hk) ?_
  intro e s N V q no x hx mx
  have na : ¬ Cut a s := fun m => no (widen ((le_max_left a d).trans (le_max_left _ k)) m)
  have nd : ¬ Cut d s := fun m => no (widen ((le_max_right a d).trans (le_max_left _ k)) m)
  have nk : ¬ Cut k s := fun m => no (widen (le_max_right _ k) m)
  obtain ⟨st, _, _, _, _, safe, go⟩ := g.action _ _ _ _ _ _ q
  have v := live s st na _ _ _ _ q (.inl rfl) safe
  obtain ⟨t, ht, mt⟩ := (g.target.cover x).mp mx
  obtain ⟨w, hw, sw, tw⟩ := common_later h st ht
  have sus : T e w := ⟨⟨hw, s, N, V, sw, q, ⟨x, hx, g.target.mono _ _ hw tw x mt⟩,
    fun y m g' => v y m ((g.side i).subset hw g')⟩, fun m => na (m.of_mem sw)⟩
  obtain ⟨t', kt, ⟨ht', z', M, W, zt, l, ⟨x', mx', hit⟩, still⟩, at'⟩ :=
    j e (sh _ _ _ _ q nd) ⟨w, sus⟩
  have ts := before kt st nk
  apply go
  have perm := live _ ht' at' _ _ _ _ l (.inr zt) still
  have zs : Mem z' s := ((ZFSet.isOrdinal_toZFSet _).mem st).isTransitive.mem_trans zt ts
  exact ⟨z', M, W, zs, l, ⟨x', mx', g.target.mono _ _ st ts _ hit⟩,
    fun y m hy => perm y m ((g.side i).subset st hy)⟩

omit g in
theorem BoundedTimes.combine {U V W : Obj β → Prop} (a : BoundedTimes U) (b : BoundedTimes V)
    (sub : ∀ s, W s → U s ∨ V s) : BoundedTimes W := by
  obtain ⟨i, hi, u⟩ := a
  obtain ⟨j, hj, v⟩ := b
  exact ⟨max i j, max_lt hi hj, fun s m => (sub s m).elim
    (fun x => widen (le_max_left _ _) (u s x)) (fun x => widen (le_max_right _ _) (v s x))⟩

theorem Run.bounds (hc : Collection β) (reg : RegularSet A) (nr : ¬ Native1 Mem (fun x => ¬ B x))
    (le : μ ≤ β) (z : Grouping.Stable h μ R f) (pb : ∀ u, Cut μ u → PartialBound (f u))
    (ub : UnionBound β μ) (u : Obj β) (c : Cut μ u) :
    BoundedTimes (Occurs r u) ∧ ∀ i, BoundedTimes (Prior r i u) := by
  induction u using WellFounded.induction
      (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf) with
  | h u ih =>
    have a := g.initial hc le ub c (fun v m => (ih v m (c.of_mem m)).1)
    have fst := g.bounded hc reg z c (pb u c) nr a
    have b : BoundedTimes (Prior r true u) := by
      apply a.combine fst
      rintro s ⟨j, v, e | ⟨rfl, rfl, _⟩, q⟩
      · exact .inl ⟨j, v, .inl e, q⟩
      · exact .inr q
    have snd := g.bounded hc reg z c (pb u c) nr b
    refine ⟨fst.combine snd (fun s => ?_), fun i => ?_⟩
    · simp only [Occurs, Bool.exists_bool, imp_self]
    · cases i
      · exact a
      · exact b

end OrdinalRecursion.Splitting.Avoid
