module

public import Friedberg_Muchnik_Ordinal_Recursion.JensenRudimentary
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

namespace OrdinalRecursion

@[expose] public section

universe u

open Order ZFSet
open scoped Ordinal

variable {n : ℕ} {x T : ZFSet.{u}} {δ : Ordinal.{u}}

private theorem finite_bound (m : Fin n → ℕ) : ∃ k, ∀ i, m i ≤ k := by
  obtain ⟨k, hk⟩ := (Set.finite_range m).bddAbove
  exact ⟨k, fun i => hk (Set.mem_range_self i)⟩

private theorem rank_bound_mono {k m : ℕ} (h : x.rank ≤ δ + k) (hm : k ≤ m) :
    x.rank ≤ δ + m :=
  h.trans ((add_le_add_iff_left δ).mpr (Nat.cast_le.mpr hm))

theorem RudExpr.rank_bound (e : RudExpr n) :
    ∃ m : ℕ, ∀ (δ : Ordinal.{u}) (v : Fin n → ZFSet.{u}),
      (∀ i, (v i).rank ≤ δ) → (e.eval v).rank ≤ δ + m := by
  induction e with
  | var i =>
    refine ⟨0, fun δ v hv => ?_⟩
    simpa [eval] using hv i
  | upair a b ha hb =>
    obtain ⟨k, hk⟩ := ha
    obtain ⟨m, hm⟩ := hb
    refine ⟨max k m + 1, fun δ v hv => ?_⟩
    rw [eval, rank_pair, Nat.cast_succ, ← add_assoc]
    exact max_le (succ_le_succ (rank_bound_mono (hk δ v hv) (le_max_left k m)))
      (succ_le_succ (rank_bound_mono (hm δ v hv) (le_max_right k m)))
  | diff a b ha _ =>
    obtain ⟨k, hk⟩ := ha
    refine ⟨k, fun δ v hv => ?_⟩
    rw [eval]
    exact (rank_mono (fun _ h => (mem_sdiff.mp h).1)).trans (hk δ v hv)
  | comp f args hf hargs =>
    obtain ⟨k, hk⟩ := hf
    choose m hm using hargs
    obtain ⟨K, hK⟩ := finite_bound m
    refine ⟨K + k, fun δ v hv => ?_⟩
    rw [eval, Nat.cast_add, ← add_assoc]
    exact hk _ _ (fun i => rank_bound_mono (hm i δ v hv) (hK i))
  | bUnion a g ha hg =>
    obtain ⟨k, hk⟩ := ha
    obtain ⟨m, hm⟩ := hg
    refine ⟨k + m, fun δ v hv => rank_le_iff.mpr ?_⟩
    intro y hy
    obtain ⟨z, hz, hy⟩ := mem_eval_bUnion.mp hy
    rw [Nat.cast_add, ← add_assoc]
    refine (rank_lt_of_mem hy).trans_le (hm _ _ ?_)
    intro i
    cases i using Fin.cases with
    | zero => exact (rank_lt_of_mem hz).le.trans (hk δ v hv)
    | succ i => exact (hv i).trans le_self_add

theorem rank_lt_of_mem_rudClosure (h : ∀ y ∈ T, y.rank ≤ δ) (hx : x ∈ rudClosure T) :
    x.rank < δ + ω := by
  have hb : ∃ m : ℕ, x.rank ≤ δ + m := by
    refine rudClosure_induction (P := fun y => ∃ m : ℕ, y.rank ≤ δ + m) hx ?_ ?_
    · intro y hy
      exact ⟨0, by simpa using h y hy⟩
    · intro n e v _ hv
      choose m hm using hv
      obtain ⟨k, hk⟩ := finite_bound m
      obtain ⟨l, hl⟩ := RudExpr.rank_bound.{u} e
      refine ⟨k + l, ?_⟩
      rw [Nat.cast_add, ← add_assoc]
      exact hl _ _ (fun i => rank_bound_mono (hm i) (hk i))
  obtain ⟨m, hm⟩ := hb
  exact hm.trans_lt ((add_lt_add_iff_left δ).mpr (Ordinal.natCast_lt_omega0 m))

namespace RudExpr

def transViolations (a : RudExpr n) : RudExpr n := diff a.union₀ a

theorem no_transViolations_iff (a : RudExpr n) (v : Fin n → ZFSet.{u}) :
    (∀ z, z ∉ a.transViolations.eval v) ↔ (a.eval v).IsTransitive := by
  rw [transViolations, eval, eval_union₀, isTransitive_iff_sUnion_subset, subset_def]
  simp only [mem_sdiff, not_and, not_not]

def ordinalViolations (a : RudExpr n) : RudExpr n :=
  union₀ (upair a.transViolations (.bUnion a (transViolations (.var 0))))

theorem no_ordinalViolations_iff (a : RudExpr n) (v : Fin n → ZFSet.{u}) :
    (∀ z, z ∉ a.ordinalViolations.eval v) ↔ (a.eval v).IsOrdinal := by
  rw [ordinalViolations, eval_union₀, eval, sUnion_pair,
    isOrdinal_iff_forall_mem_isTransitive, ← no_transViolations_iff]
  simp only [mem_union, not_or, forall_and, mem_eval_bUnion, not_exists, not_and]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h y hy
    have he := (no_transViolations_iff (.var 0) (Fin.cons y v)).mp
      (fun z => h z y hy)
    exact he
  · intro h z y hy
    apply (no_transViolations_iff (.var 0) (Fin.cons y v)).mpr _ z
    simpa only [eval, Fin.cons_zero] using h y hy

def ordinalSingleton : RudExpr (n + 1) :=
  diff (sing (.var 0)) (.bUnion (ordinalViolations (.var 0)) (sing (.var 1)))

theorem mem_ordinalSingleton (v : Fin (n + 1) → ZFSet.{u}) :
    x ∈ ordinalSingleton.eval v ↔ x = v 0 ∧ x.IsOrdinal := by
  rw [ordinalSingleton, eval, mem_sdiff, eval_sing, mem_singleton]
  simp only [mem_eval_bUnion, eval_sing, not_exists]
  refine and_congr_right fun hx => ?_
  subst x
  simpa [eval] using no_ordinalViolations_iff (.var 0) v

def ordinals (a : RudExpr n) : RudExpr n := bUnion a ordinalSingleton

@[simp] theorem eval_ordinals (a : RudExpr n) (v : Fin n → ZFSet.{u}) :
    a.ordinals.eval v = (a.eval v).sep IsOrdinal := by
  ext y
  simp only [ordinals, mem_eval_bUnion, mem_ordinalSingleton, Fin.cons_zero, mem_sep]
  simp

end RudExpr

theorem RudClosed.ordinals (h : RudClosed T) (hx : x ∈ T) : x.sep IsOrdinal ∈ T := by
  have he := h (RudExpr.ordinals (.var (0 : Fin 1))) (fun _ => x) (fun _ => hx)
  rw [RudExpr.eval_ordinals, RudExpr.eval] at he
  exact he

end

end OrdinalRecursion
