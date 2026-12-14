module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Covers

namespace OrdinalRecursion

@[expose] public section

universe u

open ZFSet

namespace RudExpr

variable {n : ℕ} {v : Fin n → ZFSet.{u}} {x : ZFSet.{u}}

def ifEmpty (a b : RudExpr n) : RudExpr n := diff b (bUnion a b.lift)

theorem mem_ifEmpty {a b : RudExpr n} :
    x ∈ (ifEmpty a b).eval v ↔ a.eval v = ∅ ∧ x ∈ b.eval v := by
  rw [ifEmpty, eval, mem_sdiff, mem_eval_bUnion, eq_empty]
  simp only [eval_lift]
  constructor
  · rintro ⟨hx, hn⟩
    exact ⟨fun y hy => hn ⟨y, hy, hx⟩, hx⟩
  · rintro ⟨he, hx⟩
    exact ⟨hx, fun ⟨y, hy, _⟩ => he y hy⟩

def ifMem (a b c : RudExpr n) : RudExpr n := ifEmpty (diff a.sing b) c

theorem mem_ifMem {a b c : RudExpr n} :
    x ∈ (ifMem a b c).eval v ↔ a.eval v ∈ b.eval v ∧ x ∈ c.eval v := by
  rw [ifMem, mem_ifEmpty, eval, eval_sing]
  simp [eq_empty]

def ifEq (a b c : RudExpr n) : RudExpr n := ifMem a b.sing c

theorem mem_ifEq {a b c : RudExpr n} :
    x ∈ (ifEq a b c).eval v ↔ a.eval v = b.eval v ∧ x ∈ c.eval v := by
  rw [ifEq, mem_ifMem, eval_sing, mem_singleton]

theorem pair_components {a b r : ZFSet.{u}} (h : ZFSet.pair a b ∈ r) :
    a ∈ ⋃₀ (⋃₀ r) ∧ b ∈ ⋃₀ (⋃₀ r) := by
  have hp : ({a, b} : ZFSet) ∈ ⋃₀ r :=
    mem_sUnion_of_mem (mem_pair.mpr (.inr rfl)) h
  exact ⟨mem_sUnion_of_mem (mem_pair.mpr (.inl rfl)) hp,
    mem_sUnion_of_mem (mem_pair.mpr (.inr rfl)) hp⟩

def overPairs (r : RudExpr n) (g : RudExpr (n + 2)) : RudExpr n :=
  bUnion r.union₀.union₀
    (.bUnion r.union₀.union₀.lift
      (.ifMem (.orderedPair (.var 1) (.var 0)) r.lift.lift g))

theorem mem_overPairs {r : RudExpr n} {g : RudExpr (n + 2)} :
    x ∈ (overPairs r g).eval v ↔ ∃ a b, ZFSet.pair a b ∈ r.eval v ∧
      x ∈ g.eval (Fin.cons b (Fin.cons a v)) := by
  simp only [overPairs, mem_eval_bUnion, eval_lift, eval_union₀, mem_ifMem, eval_orderedPair]
  constructor
  · rintro ⟨a, _, b, _, h, hx⟩
    exact ⟨a, b, h, hx⟩
  · rintro ⟨a, b, h, hx⟩
    exact ⟨a, (pair_components h).1, b, (pair_components h).2, h, hx⟩

end RudExpr

namespace FamilyBasis

open RudExpr

def initial : RudExpr 2 := sing (orderedPair (.var 0) (.var 1))

def readout : RudExpr 2 := overPairs (.var 0) (.var 0)

def pointwise (op : RudExpr 6 → RudExpr 6 → RudExpr 6) : RudExpr 2 :=
  overPairs (.var 0) (.overPairs (.var 3)
    (.ifEq (.var 3) (.var 1) (.sing (.orderedPair (.var 3)
      (op (.var 2) (.var 0))))))

def expand : RudExpr 2 :=
  overPairs (.var 0) (.bUnion (.var 0)
    (.sing (.orderedPair (.orderedPair (.var 2) (.var 0)) (.var 0))))

def pull : RudExpr 2 :=
  overPairs (.var 0) (.overPairs (.var 3)
    (.ifEq (.orderedPair (.var 3) (.var 0)) (.var 1)
      (.sing (.orderedPair (.var 1) (.var 2)))))

def gather : RudExpr 2 :=
  overPairs (.var 0) (.sing (.orderedPair (.var 1)
    (.overPairs (.var 3) (.bUnion (.union₀ (.var 1))
      (.ifEq (.var 2) (.orderedPair (.var 4) (.var 0)) (.var 1))))))

def basis : List (RudExpr 2) :=
  [initial, readout, pointwise upair, pointwise diff, expand, pull, gather]

def basisExpr : Fin 7 → RudExpr 2 := fun i => basis.get i

variable {r s a b x : ZFSet.{u}}

theorem mem_initial :
    ZFSet.pair a b ∈ initial.eval ![r, s] ↔ a = r ∧ b = s := by
  rw [initial, eval_sing, mem_singleton, eval_orderedPair, pair_inj]
  rfl

theorem mem_readout : x ∈ readout.eval ![r, s] ↔ ∃ i y, ZFSet.pair i y ∈ r ∧ x ∈ y := by
  rw [readout, mem_overPairs]
  rfl

theorem mem_pointwise (op : RudExpr 6 → RudExpr 6 → RudExpr 6)
    (f : ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (hf : ∀ (a b : RudExpr 6) (v : Fin 6 → ZFSet.{u}),
      (op a b).eval v = f (a.eval v) (b.eval v)) :
    ZFSet.pair a b ∈ (pointwise op).eval ![r, s] ↔
      ∃ x y, ZFSet.pair a x ∈ r ∧ ZFSet.pair a y ∈ s ∧ b = f x y := by
  simp only [pointwise, mem_overPairs, mem_ifEq, eval_sing, mem_singleton,
    eval_orderedPair, pair_inj, eval, hf]
  constructor
  · rintro ⟨i, x, h, j, y, k, hij, hi, hb⟩
    change i = j at hij
    change a = i at hi
    subst j i
    exact ⟨x, y, h, k, hb⟩
  · rintro ⟨x, y, h, k, rfl⟩
    exact ⟨a, x, h, a, y, k, rfl, rfl, rfl⟩

theorem mem_expand :
    ZFSet.pair a b ∈ expand.eval ![r, s] ↔
      ∃ i y, ZFSet.pair i y ∈ r ∧ b ∈ y ∧ a = ZFSet.pair i b := by
  simp only [expand, mem_overPairs, mem_eval_bUnion, eval_sing, mem_singleton,
    eval_orderedPair, pair_inj]
  constructor
  · rintro ⟨i, y, h, z, hz, rfl, rfl⟩
    exact ⟨i, y, h, hz, rfl⟩
  · rintro ⟨i, y, h, hz, rfl⟩
    exact ⟨i, y, h, b, hz, rfl, rfl⟩

theorem mem_pull :
    ZFSet.pair a b ∈ pull.eval ![r, s] ↔
      ∃ i z, ZFSet.pair i b ∈ r ∧ ZFSet.pair a z ∈ s ∧ a = ZFSet.pair i z := by
  simp only [pull, mem_overPairs, mem_ifEq, eval_sing, mem_singleton,
    eval_orderedPair, pair_inj]
  constructor
  · rintro ⟨i, y, h, j, z, hz, he, rfl, rfl⟩
    exact ⟨i, z, h, hz, he.symm⟩
  · rintro ⟨i, z, h, hz, rfl⟩
    exact ⟨i, b, h, ZFSet.pair i z, z, hz, rfl, rfl, rfl⟩

theorem mem_gather :
    ZFSet.pair a b ∈ gather.eval ![r, s] ↔
      (∃ y, ZFSet.pair a y ∈ r) ∧
      ∀ x, x ∈ b ↔ ∃ z y, ZFSet.pair (ZFSet.pair a z) y ∈ s ∧ x ∈ y := by
  rw [gather, mem_overPairs]
  constructor
  · rintro ⟨i, u, h, he⟩
    rw [eval_sing, mem_singleton, eval_orderedPair, pair_inj] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨⟨u, h⟩, ?_⟩
    intro x
    simp only [mem_overPairs, mem_eval_bUnion, mem_ifEq, eval_orderedPair, eval_union₀]
    constructor
    · rintro ⟨j, y, hj, z, _, he, hx⟩
      change j = ZFSet.pair a z at he
      subst j
      exact ⟨z, y, hj, hx⟩
    · rintro ⟨z, y, hzy, hx⟩
      have hz := (pair_components (r := ({ZFSet.pair a z} : ZFSet))
        (mem_singleton.mpr rfl)).2
      rw [sUnion_singleton] at hz
      exact ⟨ZFSet.pair a z, y, hzy, z, hz, rfl, hx⟩
  · rintro ⟨⟨u, h⟩, hb⟩
    refine ⟨a, u, h, ?_⟩
    rw [eval_sing, mem_singleton, eval_orderedPair, pair_inj]
    refine ⟨rfl, ZFSet.ext ?_⟩
    intro x
    rw [hb]
    simp only [mem_overPairs, mem_eval_bUnion, mem_ifEq, eval_orderedPair, eval_union₀]
    constructor
    · rintro ⟨z, y, hzy, hx⟩
      have hz := (pair_components (r := ({ZFSet.pair a z} : ZFSet))
        (mem_singleton.mpr rfl)).2
      rw [sUnion_singleton] at hz
      exact ⟨ZFSet.pair a z, y, hzy, z, hz, rfl, hx⟩
    · rintro ⟨j, y, hj, z, _, he, hx⟩
      change j = ZFSet.pair a z at he
      subst j
      exact ⟨z, y, hj, hx⟩

end FamilyBasis

end

end OrdinalRecursion
