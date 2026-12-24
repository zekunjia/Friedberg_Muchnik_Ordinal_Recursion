module

public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.InjectionTable
public import Friedberg_Muchnik_Ordinal_Recursion.High.Objects

@[expose] public section

namespace OrdinalRecursion.Splitting.OmegaRun

open Order Ordinal ZFSet High Eval

universe u

theorem settles {act : ℕ → ℕ → Prop}
    (injury : ∀ k s t, s < t → act k s → act k t →
      ∃ j < k, ∃ u, s ≤ u ∧ u < t ∧ act j u) (k : ℕ) :
    ∃ n, ∀ j ≤ k, ∀ s ≥ n, ¬ act j s := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have earlier : ∃ n, ∀ j < k, ∀ s ≥ n, ¬ act j s := by
      cases k with
      | zero => exact ⟨0, fun j h => (Nat.not_lt_zero j h).elim⟩
      | succ k =>
        obtain ⟨n, e⟩ := ih k (Nat.lt_succ_self _)
        exact ⟨n, fun j hj => e j (Nat.le_of_lt_succ hj)⟩
    obtain ⟨n, e⟩ := earlier
    by_cases later : ∃ s ≥ n, act k s
    · obtain ⟨s, hs, a⟩ := later
      refine ⟨s+1, fun j hj t ht b => ?_⟩
      rcases hj.lt_or_eq with l | rfl
      · exact e j l t (hs.trans ((Nat.le_succ s).trans ht)) b
      obtain ⟨i, hi, u, su, _, v⟩ := injury j s t ht a b
      exact e i hi u (hs.trans su) v
    refine ⟨n, fun j hj t ht b => ?_⟩
    rcases hj.lt_or_eq with l | rfl
    · exact e j l t ht b
    · exact later ⟨t, ht, b⟩

variable {β : Ordinal.{u}}

theorem pair_rank (a b : ZFSet.{u}) :
    a.rank < (ZFSet.pair a b).rank ∧ b.rank < (ZFSet.pair a b).rank := by
  have m : ({a,b} : ZFSet) ∈ ZFSet.pair a b := mem_pair.mpr (.inr rfl)
  exact ⟨(rank_lt_of_mem (mem_pair.mpr (.inl rfl))).trans (rank_lt_of_mem m),
    (rank_lt_of_mem (mem_pair.mpr (.inr rfl))).trans (rank_lt_of_mem m)⟩

theorem fst_rank (x : Obj β) : (High.fst x).val.rank ≤ x.val.rank := by
  apply rank_le_iff.mpr
  intro z hz
  simp only [High.fst, High.fstCode, RudExpr.evalObj, RudExpr.mem_overPairs,
    RudExpr.eval_sing, mem_singleton] at hz
  obtain ⟨a, b, e, m⟩ := hz
  change ZFSet.pair a b = x.val at e
  rw [← e]
  exact (rank_lt_of_mem (show z ∈ a from m)).trans (pair_rank _ _).1

theorem no_cycle {k r H j w y s U t : Obj β} (row : RowAt H j w)
    (eq : High.fst w = Eval.pair y (Eval.pair s U))
    (m : Mem (Eval.pair (Eval.pair k (Eval.pair r H)) t) U) : False := by
  have a := fst_rank w
  rw [eq, pair_val, pair_val] at a
  have b : U.val.rank < w.val.rank :=
    ((pair_rank _ _).2.trans (pair_rank _ _).2).trans_le a
  have c : w.val.rank < H.val.rank :=
    (pair_rank j.val w.val).2.trans (rank_lt_of_mem row)
  have d : H.val.rank < U.val.rank :=
    (((pair_rank r.val H.val).2.trans (pair_rank k.val _).2).trans
      (pair_rank _ t.val).1).trans (rank_lt_of_mem m)
  exact lt_irrefl _ ((b.trans c).trans d)

end OrdinalRecursion.Splitting.OmegaRun
