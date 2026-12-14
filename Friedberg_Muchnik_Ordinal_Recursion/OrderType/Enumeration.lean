module

public import Friedberg_Muchnik_Ordinal_Recursion.OrderType.Index

@[expose] public section

namespace OrdinalRecursion.OrderType

open Ordinal Order ZFSet Decision

universe u
variable {β δ : Ordinal.{u}} {X x y z a b : Obj β}

def Below (X : Obj β) : Prop := X.val ⊆ (projectum β).toZFSet

theorem compare (h : IsSuccLimit β) (cx : Cut (projectum β) x) (cy : Cut (projectum β) y) :
    Mem x y ∨ x = y ∨ Mem y x := by
  obtain ⟨i, hi, rfl⟩ := (cut_iff h (projectum_le h) x).1 cx
  obtain ⟨j, hj, rfl⟩ := (cut_iff h (projectum_le h) y).1 cy
  rw [point_mem, point_eq, point_mem]
  exact lt_trichotomy i j

theorem Index.cuts (h : IsSuccLimit β) (l : CofBelow β) (e : Index X x y) :
    Cut (projectum β) x ∧ Cut (projectum β) y ∧ Mem x X := by
  obtain ⟨t, u, v, _⟩ := (index_eq h l).1 e
  exact ⟨t, u, v⟩

theorem Index.unique (h : IsSuccLimit β) (l : CofBelow β) (e : Index X x a) (f : Index X x b) :
    a = b := by
  have p := (index_eq h l).1 e
  have q := (index_eq h l).1 f
  rcases compare h p.2.1 q.2.1 with m | r | m
  · exact (p.2.2.2.2.1 (q.2.2.2.2.2 _ m)).elim
  · exact r
  · exact (q.2.2.2.2.1 (p.2.2.2.2.2 _ m)).elim

theorem Index.strict (h : IsSuccLimit β) (l : CofBelow β) (e : Index X x a)
    (f : Index X y b) (lt : Mem x y) : Mem a b := by
  have p := (index_eq h l).1 e
  have q := (index_eq h l).1 f
  rcases compare h p.2.1 q.2.1 with m | rfl | m
  · exact m
  · exact (q.2.2.2.2.1 ⟨x, lt, e⟩).elim
  · obtain ⟨z, t, g⟩ := p.2.2.2.2.2 b m
    obtain ⟨i, hi, ex⟩ := mem_toZFSet_iff.1 q.1
    have tr : y.val.IsTransitive := ex ▸ (isOrdinal_toZFSet i).isTransitive
    exact (q.2.2.2.2.1 ⟨z, tr.mem_trans t lt, g⟩).elim

theorem Index.injective (h : IsSuccLimit β) (l : CofBelow β) (e : Index X x a)
    (f : Index X y a) : x = y := by
  rcases compare h (e.cuts h l).1 (f.cuts h l).1 with m | rfl | m
  · exact (mem_irrefl _ (e.strict h l f m)).elim
  · rfl
  · exact (mem_irrefl _ (f.strict h l e m)).elim

theorem index_total (h : IsSuccLimit β) (l : CofBelow β) (sub : Below X)
    (hx : Mem x X) : ∃! a, Index X x a := by
  obtain ⟨i, hi, rfl⟩ := (cut_iff h (projectum_le h) x).1 (sub hx)
  let w := point h (hi.trans_le (projectum_le h))
  let free := {j : Ordinal.{u} | j ≤ i ∧
    ¬ ∃ z y, Mem z w ∧ Index X z y ∧ y.val = j.toZFSet}
  have avail : i ∈ free := by
    refine ⟨le_rfl, ?_⟩
    rintro ⟨z, y, lt, p, eq⟩
    obtain ⟨j, hj, ez⟩ := mem_toZFSet_iff.1 (show Cut i z from lt)
    rcases ((index_eq h l).1 p).2.2.2.1 with m | rfl
    · change y.val ∈ z.val at m
      rw [eq, ← ez, toZFSet_mem_toZFSet_iff] at m
      exact hj.not_ge m.le
    · exact hj.ne (toZFSet_injective (ez.trans eq))
  let j := sInf free
  have hj : j ∈ free := csInf_mem ⟨i, avail⟩
  have sm := hj.1.trans_lt hi
  let a := point h (sm.trans_le (projectum_le h))
  have r : Index X w a := by
    refine (index_eq h l).2 ⟨(cut_point h _).2 hi, (cut_point h _).2 sm, hx, ?_, ?_, ?_⟩
    · exact hj.1.lt_or_eq.imp (point_mem h _ _).2 (point_eq h _ _).2
    · rintro ⟨z, hz, g⟩
      exact hj.2 ⟨z, a, hz, g, rfl⟩
    · intro t ht
      obtain ⟨k, hk, et⟩ := mem_toZFSet_iff.1 (show Cut j t from ht)
      by_contra no
      apply hk.not_ge
      refine csInf_le (s := free) ⟨0, fun _ _ => zero_le⟩ ⟨hk.le.trans hj.1, ?_⟩
      rintro ⟨z, y, hz, g, ey⟩
      have eq : y = t := Subtype.ext (ey.trans et)
      exact no ⟨z, hz, eq ▸ g⟩
  exact ⟨a, r, fun _ t => t.unique h l r⟩

def Realized (X : Obj β) (i : Ordinal.{u}) : Prop :=
  ∃ x y, Index X x y ∧ y.val = i.toZFSet

/-- The least ordinal omitted by `Index`. For a nonzero limit β with `CofBelow β`
and `X ⊆ β∗`, this is the order type of `X` by `index_total`, `Index.strict` and `index_range`.
The equivalence for `length X = β∗` is `OrderType.fullSupport_iff`. -/
noncomputable def length (X : Obj β) : Ordinal.{u} :=
  sInf {i | ¬ Realized X i}

theorem top_missing (h : IsSuccLimit β) (l : CofBelow β) (X : Obj β) :
    ¬ Realized X (projectum β) := by
  rintro ⟨x, y, g, eq⟩
  have m : y.val ∈ (projectum β).toZFSet := (g.cuts h l).2.1
  exact mem_irrefl _ (eq ▸ m)

theorem length_le (h : IsSuccLimit β) (l : CofBelow β) (X : Obj β) : length X ≤ projectum β :=
  csInf_le (s := {i | ¬ Realized X i}) ⟨0, fun _ _ => zero_le⟩ (top_missing h l X)

theorem realized_iff (h : IsSuccLimit β) (l : CofBelow β) :
    Realized X δ ↔ δ < length X := by
  have none : ¬ Realized X (length X) :=
    csInf_mem (s := {i | ¬ Realized X i}) ⟨_, top_missing h l X⟩
  constructor
  · rintro ⟨x, y, e, eq⟩
    apply lt_of_not_ge
    intro ge
    rcases ge.eq_or_lt with rfl | lt
    · exact none ⟨x, y, e, eq⟩
    · let t := point h ((length_le h l X).trans_lt (l.proper h))
      have ty : Mem t y := by
        change (length X).toZFSet ∈ y.val
        rw [eq]
        exact toZFSet_mem_toZFSet_iff.2 lt
      obtain ⟨z, _, ez⟩ := ((index_eq h l).1 e).2.2.2.2.2 t ty
      exact none ⟨z, t, ez, rfl⟩
  · intro lt
    exact Classical.byContradiction fun no => lt.not_ge
      (csInf_le (s := {i | ¬ Realized X i}) ⟨0, fun _ _ => zero_le⟩ no)

theorem index_range (h : IsSuccLimit β) (l : CofBelow β) :
    (∃ x, Index X x y) ↔ Cut (length X) y := by
  constructor
  · rintro ⟨x, g⟩
    obtain ⟨i, _, eq⟩ := mem_toZFSet_iff.1 (g.cuts h l).2.1
    exact mem_toZFSet_iff.2 ⟨i, (realized_iff h l).1 ⟨x, y, g, eq.symm⟩, eq⟩
  · intro m
    obtain ⟨i, hi, e⟩ := mem_toZFSet_iff.1 m
    obtain ⟨z, t, q, b⟩ := (realized_iff h l).2 hi
    exact ⟨z, (show t = y from Subtype.ext (b.trans e)) ▸ q⟩

theorem longEnough_iff (h : IsSuccLimit β) (l : CofBelow β) (ht : δ < β) :
    LongEnough X (point h ht) ↔ δ ≤ length X := by
  constructor
  · intro g
    by_contra! bad
    let t := point h (bad.trans ht)
    obtain ⟨x, _, r⟩ := g t ((point_mem h _ _).2 bad)
    exact lt_irrefl _ ((cut_point h _).1 ((index_range h l).1 ⟨x, r⟩))
  · intro le y hy
    obtain ⟨x, r⟩ := (index_range h l (X := X) (y := y)).2 (toZFSet_subset_toZFSet_iff.2 le hy)
    exact ⟨x, (r.cuts h l).2.2, r⟩

noncomputable def reverse (G : Obj β) : Obj β := Pairing.reverseCode.evalObj ![G]

theorem reverse_row {G : Obj β} : RowAt (reverse G) y x ↔ RowAt G x y := by
  unfold RowAt Mem reverse
  rw [Eval.pair_val, Eval.pair_val]
  simp only [RudExpr.evalObj, Pairing.reverseCode, RudExpr.mem_overPairs, RudExpr.eval_sing,
    mem_singleton, RudExpr.eval_orderedPair, RudExpr.eval, pair_inj]
  constructor
  · rintro ⟨a, b, m, e, d⟩
    exact d.symm ▸ e.symm ▸ m
  · exact fun r => ⟨_, _, r, rfl, rfl⟩

theorem enum_table (h : IsSuccLimit β) (l : CofBelow β) (X : Obj β) :
    ∃ F, ∀ x y, RowAt F y x ↔ Index X x y := by
  obtain ⟨G, _, eq⟩ := inverse_table h l X
  exact ⟨reverse G, fun x y => reverse_row.trans (eq x y)⟩

theorem inj_into (h : IsSuccLimit β) (l : CofBelow β) (ht : δ < β)
    (g : LongEnough X (point h ht)) : ∃ J, InjectionTable (point h ht) X J := by
  obtain ⟨F, e⟩ := enum_table h l X
  refine ⟨F, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, r⟩ := g _ hy
    exact ⟨x, hx, (e _ _).2 r⟩
  · intro x _ z _ y _ w _ s t
    have a := (e _ _).1 s
    have b := (e _ _).1 t
    exact ⟨by rintro rfl; exact a.injective h l b, by rintro rfl; exact a.unique h l b⟩

end OrdinalRecursion.OrderType
