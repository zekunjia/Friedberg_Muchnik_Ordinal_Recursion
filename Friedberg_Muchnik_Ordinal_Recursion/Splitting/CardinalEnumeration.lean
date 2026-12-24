module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.CardinalReflection
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Supports

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order ZFSet Decision

universe u
variable {β α ρ μ : Ordinal.{u}} {P Q F G X x y z : Obj β}

namespace CardinalEnumeration

theorem history (h : IsSuccLimit β) (pp : μ < β) (r : RelationBound β μ)
    (a : α < μ) (v : Solves (OrderType.Rule X) (point h (a.trans pp)) (point h pp) F) :
    F.val ∈ S μ := by
  apply r α a F.val F.property
  intro z hz
  obtain ⟨x, hx, y, hy, e⟩ := v.1 (objOfMem (y := F) hz) hz
  have ex : z = ZFSet.pair x.val y.val := congrArg Subtype.val e
  have hr : RowAt F x y := by rw [RowAt, ← e]; exact hz
  obtain ⟨_, m | rfl, _⟩ := (v.2 x hx y hy).mp hr
  · rw [ex]
    exact pair_mem_prod.2 ⟨hx, (isOrdinal_toZFSet α).isTransitive.mem_trans m hx⟩
  · rw [ex]
    exact pair_mem_prod.2 ⟨hx, hx⟩

theorem solve_limit (h : IsSuccLimit β) (hb : α < β) (hl : IsSuccLimit α)
    {A : Obj β → Obj β → Obj β → Prop} {D L : Obj β} (a : LocalRule A)
    (tr : L.val.IsTransitive)
    (mem : ∀ i, ∀ hi : i < α, ∀ F, Solves A (point h (hi.trans hb)) D F → Mem F L)
    (ih : ∀ i, ∀ hi : i < α, ∃ F, Solves A (point h (hi.trans hb)) D F) :
    ∃ H, Solves A (point h hb) D H := by
  let D0 := point h hb
  let p := fun z : Obj β => ∃ x, Mem x D0 ∧
    ∃ F, Mem F L ∧ Solves A x D F ∧ Mem z F
  have b : Bounded Mem (coords 1) (fun w => p (w 0)) := by
    have z := @Term.coord (Obj β) 1 0
    have x := Term.last (v := coords (α := Obj β) 1)
    exact (Term.param D0).simple.bex ((Term.param L).simple.bex
      ((a.bounded_solves x.lift (.param D) .last).conj (.mem z.lift.lift .last)))
  obtain ⟨H, he⟩ := Bounded.separate (p := p) b L
  have agrees {i} {F : Obj β} (hi : i < α)
      (v : Solves A (point h (hi.trans hb)) D F)
      (x : Obj β) (hx : Mem x (point h (hi.trans hb))) (y : Obj β) :
      RowAt H x y ↔ RowAt F x y := by
    unfold RowAt
    rw [he]
    constructor
    · rintro ⟨_, j, hj, G, _, w, eg⟩
      obtain ⟨t, ht, rfl⟩ := (cut_iff h hb.le j).mp hj
      have hx' := (w.1.row eg).1
      obtain ⟨k, hk, rfl⟩ := (cut_iff h (hi.trans hb).le x).mp hx
      exact (w.agree h _ _ v ((point_mem h _ _).mp hx') hk y).mp eg
    · intro e
      have mem := mem _ hi F v
      exact ⟨tr.mem_trans e mem, _, (point_mem h _ _).mpr hi, F, mem, v, e⟩
  refine ⟨H, ?_, ?_⟩
  · intro z hz
    obtain ⟨_, i, hi, F, _, v, et⟩ := (he _).mp hz
    obtain ⟨x, hx, y, hy, e⟩ := v.1 z et
    exact ⟨x, (isOrdinal_toZFSet α).isTransitive.mem_trans hx hi, y, hy, e⟩
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := (cut_iff h hb.le x).mp hx
    have hs := hl.succ_lt hi
    obtain ⟨F, v⟩ := ih _ hs
    have eq : cut (point h (hi.trans hb)) H = cut (point h (hi.trans hb)) F := by
      apply cut_eq
      intro z hz
      exact agrees hs v z (toZFSet_subset_toZFSet_iff.mpr (lt_succ i).le hz)
    rw [eq, agrees hs v _ ((point_mem h _ _).mpr (lt_succ i))]
    exact v.2 _ ((point_mem h _ _).mpr (lt_succ i)) y hy

theorem solve (h : IsSuccLimit β) (pp : μ < β) (l : IsSuccLimit μ)
    (r : RelationBound β μ) (X : Obj β) (ha : α ≤ μ) :
    ∃ H, Solves (OrderType.Rule X) (point h (ha.trans_lt pp)) (point h pp) H := by
  let A := OrderType.Rule X
  have a := OrderType.rule_local X

  induction α using Ordinal.limitRecOn with
  | zero =>
    refine ⟨(ops h).empty, fun z hz => ((ops h).empty_spec z hz).elim, ?_⟩
    intro x hx
    obtain ⟨i, hi, _⟩ := mem_toZFSet_iff.mp (show Cut 0 x from hx)
    exact (hi.not_ge zero_le).elim
  | add_one α ih =>
    obtain ⟨H, v⟩ := ih ((lt_succ α).le.trans ha)
    exact a.extend h (ha.trans_lt pp) v
  | limit α hl ih =>
    let L : Obj β := ⟨S μ, by rw [← C_eq_S l]; exact (C_mem_S h).2 pp⟩
    exact solve_limit h _ hl a (L := L) (S_transitive _)
      (fun i hi _ => history h pp r (hi.trans_le ha))
      (fun i hi => ih i hi (hi.le.trans ha))

variable (h : IsSuccLimit β) {pp : μ < β}
    (v : Solves (OrderType.Rule X) (point h pp) (point h pp) G)
include v

theorem row : RowAt G x y ↔ Cut μ x ∧ Cut μ y ∧ Mem x X ∧ (Mem y x ∨ y = x) ∧
    (¬ ∃ i, Mem i x ∧ RowAt G i y) ∧ ∀ t, Mem t y → ∃ i, Mem i x ∧ RowAt G i t := by
  have used (z) : OrderType.Used x (cut x G) z ↔ ∃ i, Mem i x ∧ RowAt G i z := by
    simp only [OrderType.Used, cut_row, and_self_left]
  constructor
  · intro m
    obtain ⟨a, b⟩ := v.1.row m
    obtain ⟨d, e, f, g⟩ := (v.2 x a y b).1 m
    exact ⟨a, b, d, e, mt (used _).2 f, fun _ ht => (used _).1 (g _ ht)⟩
  · rintro ⟨u, w, d, e, f, g⟩
    exact (v.2 x u y w).2 ⟨d, e, mt (used _).1 f, fun _ ht => (used _).2 (g _ ht)⟩

theorem total (s : ∀ x, Mem x X → Cut μ x) (m : Mem x X) : ∃ y, RowAt G x y := by
  obtain ⟨i, hi, rfl⟩ := (cut_iff h pp.le x).1 (s x m)
  let w := point h (hi.trans pp)
  let free := {j : Ordinal.{u} | j ≤ i ∧ ¬ ∃ z y, Mem z w ∧ RowAt G z y ∧ y.val = j.toZFSet}
  have avail : i ∈ free := by
    refine ⟨le_rfl, ?_⟩
    rintro ⟨z, y, lt, p, eq⟩
    obtain ⟨j, hj, ez⟩ := mem_toZFSet_iff.1 (show Cut i z from lt)
    rcases ((row h v).1 p).2.2.2.1 with m | rfl
    · change y.val ∈ z.val at m
      rw [eq, ← ez, toZFSet_mem_toZFSet_iff] at m
      exact hj.not_ge m.le
    · exact hj.ne (toZFSet_injective (ez.trans eq))
  obtain ⟨j, hj, low⟩ := wellFounded_lt.has_min free ⟨i, avail⟩
  have sm := hj.1.trans_lt hi
  let a := point h (sm.trans pp)
  refine ⟨a, (row h v).2 ⟨(cut_point h _).2 hi, (cut_point h _).2 sm, m, ?_, ?_, ?_⟩⟩
  · exact hj.1.lt_or_eq.imp (point_mem h _ _).2 (point_eq h _ _).2
  · rintro ⟨z, hz, g⟩
    exact hj.2 ⟨z, a, hz, g, rfl⟩
  · intro t ht
    obtain ⟨k, hk, et⟩ := mem_toZFSet_iff.1 (show Cut j t from ht)
    by_contra no
    refine low k ⟨hk.le.trans hj.1, ?_⟩ hk
    rintro ⟨z, y, hz, g, ey⟩
    have eq : y = t := Subtype.ext (ey.trans et)
    exact no ⟨z, hz, eq ▸ g⟩

omit v in
theorem compare (a : Cut μ x) (b : Cut μ y) : Mem x y ∨ x = y ∨ Mem y x := by
  obtain ⟨i, _, e⟩ := mem_toZFSet_iff.1 a
  obtain ⟨j, _, f⟩ := mem_toZFSet_iff.1 b
  rw [← Subtype.val_inj]
  unfold Mem
  rw [← e, ← f, toZFSet_mem_toZFSet_iff, toZFSet_mem_toZFSet_iff, toZFSet_injective.eq_iff]
  exact lt_trichotomy i j

theorem injects (p : RowAt G x y) (q : RowAt G z F) : x = z ↔ y = F := by
  have a := (row h v).1 p
  have b := (row h v).1 q
  constructor
  · rintro rfl
    rcases compare a.2.1 b.2.1 with m | eq | m
    · exact (a.2.2.2.2.1 (b.2.2.2.2.2 _ m)).elim
    · exact eq
    · exact (b.2.2.2.2.1 (a.2.2.2.2.2 _ m)).elim
  · rintro rfl
    rcases compare a.1 b.1 with m | eq | m
    · exact (b.2.2.2.2.1 ⟨_, m, p⟩).elim
    · exact eq
    · exact (a.2.2.2.2.1 ⟨_, m, q⟩).elim

theorem cut_or_covers (s : ∀ x, Mem x X → Cut μ x) (b : ρ < β) :
    (∃ t, Cut ρ t ∧ InjectionTable X t G) ∨
      ∀ y, Cut ρ y → ∃ x, Mem x X ∧ RowAt G x y := by
  by_cases yes : ∀ y, Cut ρ y → ∃ x, Mem x X ∧ RowAt G x y
  · exact .inr yes
  obtain ⟨y, cy, no⟩ := not_forall.mp yes |>.imp fun _ k => not_imp.mp k
  refine .inl ⟨y, cy, ?_, fun _ _ _ _ _ _ _ _ u w => injects h v u w⟩
  intro x mx
  obtain ⟨z, p⟩ := total h v s mx
  have k := (row h v).1 p
  have zz : Cut β z := toZFSet_subset_toZFSet_iff.2 pp.le k.2.1
  have yy : Cut β y := toZFSet_subset_toZFSet_iff.2 b.le cy
  rcases compare zz yy with m | rfl | m
  · exact ⟨z, m, p⟩
  · exact (no ⟨x, mx, p⟩).elim
  · obtain ⟨a, _, q⟩ := k.2.2.2.2.2 y m
    exact (no ⟨a, ((row h v).1 q).2.2.1, q⟩).elim

end CardinalEnumeration

theorem inverse_rows (F : Obj β) : ∃ G, ∀ x y, RowAt G x y ↔ RowAt F y x := by
  let r : RudExpr 1 := .overPairs (.var 0) (.sing (.orderedPair (.var 0) (.var 1)))
  refine ⟨r.evalObj ![F], ?_⟩
  intro x y
  simp only [RowAt, Mem, r, Eval.pair_val, RudExpr.evalObj, RudExpr.mem_overPairs,
    RudExpr.eval_sing, mem_singleton, RudExpr.eval_orderedPair, pair_inj]
  constructor
  · rintro ⟨a, b, m, eq, eq'⟩
    change ZFSet.pair a b ∈ F.val at m
    rw [eq, eq']
    exact m
  · exact fun m => ⟨_, _, m, rfl, rfl⟩

theorem image_rows (j : InjectionTable P Q F) :
    ∃ X G, Included X Q ∧ InjectionTable P X F ∧ InjectionTable X P G := by
  have b : Bounded Mem (coords 1) (fun w => ∃ x, Mem x P ∧ RowAt F x (w 0)) :=
    (Term.param P).simple.bex (.rowAt (.param F) .last (Term.coord 0).lift)
  obtain ⟨T, e⟩ := b.separate (p := fun t => ∃ x, Mem x P ∧ RowAt F x t) Q
  have sub : Included T Q := fun x m => ((e x).1 m).1
  obtain ⟨G, g⟩ := inverse_rows F
  refine ⟨T, G, sub, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x m
    obtain ⟨y, hy, k⟩ := j.1 x m
    exact ⟨_, (e y).2 ⟨hy, x, m, k⟩, k⟩
  · exact fun x m y n i a k c => j.2 x m y n i (sub i a) k (sub k c)
  · intro y m
    obtain ⟨x, hx, k⟩ := ((e y).1 m).2
    exact ⟨_, hx, (g _ _).2 k⟩
  · intro i a k c x m y n u v
    exact (j.2 x m y n i (sub i a) k (sub k c) ((g _ _).1 u) ((g _ _).1 v)).symm

theorem injection_comparison (h : IsSuccLimit β) (b : ρ < β)
    (p : μ < β) (l : IsSuccLimit μ) (r : RelationBound β μ)
    (j : InjectionTable P (point h p) F) :
    (∃ t G, Cut ρ t ∧ InjectionTable P t G) ∨
      ∃ G, InjectionTable (point h b) P G := by
  obtain ⟨X, B, sub, u, v⟩ := image_rows j
  obtain ⟨G, sol⟩ := CardinalEnumeration.solve h p l r X le_rfl
  rcases CardinalEnumeration.cut_or_covers h sol sub b with ⟨t, ct, a⟩ | q
  · obtain ⟨I, i⟩ := u.compose a
    exact .inl ⟨t, I, ct, i⟩
  obtain ⟨R, e⟩ := inverse_rows G
  have g : InjectionTable (point h b) X R := by
    refine ⟨?_, ?_⟩
    · intro y m
      obtain ⟨x, hx, k⟩ := q y m
      exact ⟨_, hx, (e _ _).2 k⟩
    · intro i _ k _ x _ y _ z w
      exact (CardinalEnumeration.injects h sol ((e _ _).1 z) ((e _ _).1 w)).symm
  exact .inr (g.compose v)

theorem LimitLevels.comparison (ll : LimitLevels β) (h : IsSuccLimit β)
    (b : ρ < β) (P : Obj β) :
    (∃ t G, Cut ρ t ∧ InjectionTable P t G) ∨
      ∃ G, InjectionTable (point h b) P G := by
  obtain ⟨μ, m, hw, _, i⟩ := ll.inject h P
  exact injection_comparison h b m.1 (m.isSuccLimit h hw) (ll.relationBound h m hw) i

end OrdinalRecursion.Splitting
