module

public import Friedberg_Muchnik_Ordinal_Recursion.High.Objects
public import Friedberg_Muchnik_Ordinal_Recursion.MatrixTest.RudMatrix
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.Exhaustion

@[expose] public section

namespace OrdinalRecursion.HighOrdinal

open Ordinal Order High

universe u

class Balanced (β : Ordinal.{u}) : Prop where
  isLimit : IsSuccLimit β
  large : projectum β ≤ sigmaOneCof β

open Balanced renaming isLimit → limit

variable {β : Ordinal.{u}} [Balanced β]

noncomputable def first : CofinalityIndex β := ⟨0, (sigmaOneCof_limit limit).pos⟩

noncomputable def later (s : CofinalityIndex β) : CofinalityIndex β :=
  ⟨succ s.val, (sigmaOneCof_limit limit).succ_lt s.property⟩

theorem lt_later (s : CofinalityIndex β) : s < later s := lt_succ s.val

noncomputable def zero : Obj β := (ops limit).empty

theorem zero_empty (x : Obj β) : ¬ Mem x zero := (ops limit).empty_spec _

noncomputable def number (n : CofinalityIndex β) : Obj β :=
  point limit (n.property.trans_le (sigmaOneCof_le limit))

theorem number_mem {n m : CofinalityIndex β} : Mem (number n) (number m) ↔ n < m :=
  point_mem limit _ _

theorem number_eq {n m : CofinalityIndex β} : number n = number m ↔ n = m :=
  (point_eq limit _ _).trans Subtype.val_inj

theorem number_cut (n : CofinalityIndex β) : Cut (sigmaOneCof β) (number n) :=
  (cut_point limit _).2 n.property

theorem cut_number {i : Obj β} (h : Cut (sigmaOneCof β) i) : ∃ n, i = number n := by
  obtain ⟨j, hj, rfl⟩ := (cut_iff limit (sigmaOneCof_le limit) _).1 h
  exact ⟨⟨j, hj⟩, rfl⟩

theorem mem_number {i : Obj β} {n : CofinalityIndex β} (h : Mem i (number n)) :
    ∃ m < n, i = number m := by
  obtain ⟨j, hj, rfl⟩ := (cut_iff limit (n.property.le.trans (sigmaOneCof_le limit)) i).1 h
  exact ⟨⟨j, hj.trans n.property⟩, hj, rfl⟩

noncomputable def index (x : Obj β) : CofinalityIndex β := by
  let _ : Nonempty (CofinalityIndex β) := ⟨first⟩
  exact Function.invFun number x

theorem index_number (n : CofinalityIndex β) : index (number n) = n := by
  let _ : Nonempty (CofinalityIndex β) := ⟨first⟩
  exact Function.leftInverse_invFun (f := number) (fun _ _ h => number_eq.1 h) n

noncomputable def PoolGraph : Obj β → Obj β → Prop :=
  Classical.choose (native_exhaustion limit)

theorem pool_spec : Exhaustion limit (@PoolGraph β _) :=
  Classical.choose_spec (native_exhaustion limit)

noncomputable def PoolCheck : Obj β → Obj β → Obj β → Prop :=
  Classical.choose (pool_spec.native.matrix3 limit)

theorem pool_bounded : Matrix3 (@PoolCheck β _) :=
  (Classical.choose_spec (pool_spec.native.matrix3 limit)).1

theorem pool_iff (i L : Obj β) : PoolGraph i L ↔ ∃ w, PoolCheck i L w :=
  (Classical.choose_spec (pool_spec.native.matrix3 limit)).2 i L

noncomputable def level (n : CofinalityIndex β) : Obj β :=
  Classical.choose (pool_spec.total _ (number_cut n)).exists

theorem has_level (n : CofinalityIndex β) : PoolGraph (number n) (level (β := β) n) :=
  Classical.choose_spec (pool_spec.total _ (number_cut n)).exists

theorem pool_eq {n : CofinalityIndex β} {L w : Obj β}
    (h : PoolCheck (number n) L w) : L = level n :=
  (pool_spec.total _ (number_cut n)).unique ((pool_iff _ _).2 ⟨w, h⟩) (has_level n)

theorem level_trans (n : CofinalityIndex β) : (level (β := β) n).val.IsTransitive :=
  pool_spec.transitive _ _ (has_level n)

theorem level_mono {x : Obj β} {n m : CofinalityIndex β} (h : n ≤ m) (hx : Mem x (level n)) :
    Mem x (level m) := by
  rcases h.eq_or_lt with rfl | lt
  · exact hx
  · exact pool_spec.increasing _ _ _ _ (has_level n) (has_level m) (number_mem.2 lt) hx

theorem level_cover (x : Obj β) : ∃ n, Mem x (level n) := by
  obtain ⟨i, L, g, hx⟩ := pool_spec.covers x
  have hi := pool_spec.domain _ _ g
  obtain ⟨n, rfl⟩ := cut_number hi
  obtain ⟨w, hw⟩ := (pool_iff _ _).1 g
  exact ⟨n, pool_eq hw ▸ hx⟩

noncomputable def Program : Obj β → Obj β → Prop := Classical.choose (names limit)

theorem program_spec : Native2 Mem (@Program β _) ∧ ListsLevel (projectum β) (@Program β _) :=
  Classical.choose_spec (names limit)

noncomputable def ProgramCheck : Obj β → Obj β → Obj β → Prop :=
  Classical.choose (program_spec.1.matrix3 limit)

theorem program_bounded : Matrix3 (@ProgramCheck β _) :=
  (Classical.choose_spec (program_spec.1.matrix3 limit)).1

theorem program_iff (i e : Obj β) : Program i e ↔ ∃ w, ProgramCheck i e w :=
  (Classical.choose_spec (program_spec.1.matrix3 limit)).2 i e

theorem program_cover (e : Obj β) : ∃ n w, ProgramCheck (number n) e w := by
  obtain ⟨i, hi⟩ := program_spec.2.onto e
  have t := program_spec.2.domain _ _ hi
  replace t : Cut (sigmaOneCof β) i := (toZFSet_subset_toZFSet_iff.2 (Balanced.large (β := β))) t
  obtain ⟨n, rfl⟩ := cut_number t
  exact ⟨n, (program_iff _ _).1 hi⟩

theorem projections_in {x T : Obj β} (h : T.val.IsTransitive) (z : Mem zero T) (m : Mem x T) :
    Mem (fst x) T ∧ Mem (snd x) T := by
  by_cases p : ∃ a b, ZFSet.pair a b = x.val
  · obtain ⟨a, b, e⟩ := p
    have hh : ZFSet.pair a b ∈ S β := e.symm ▸ x.property
    have u : ({a, b} : ZFSet) ∈ S β := (S_transitive β).mem_trans
      (ZFSet.mem_pair.2 (.inr rfl)) hh
    let a' : Obj β := ⟨a, (S_transitive β).mem_trans (ZFSet.mem_pair.2 (.inl rfl)) u⟩
    let b' : Obj β := ⟨b, (S_transitive β).mem_trans (ZFSet.mem_pair.2 (.inr rfl)) u⟩
    have eq : x = Eval.pair a' b' := Subtype.ext e.symm
    rw [eq, fst_pair, snd_pair]
    exact trans_pair h (eq ▸ m)
  · have f : fst x = zero := by
      apply obj_ext
      intro y
      refine iff_of_false (fun t => ?_) (zero_empty _)
      obtain ⟨a, b, u, _⟩ := RudExpr.mem_overPairs.1 t
      rw [RudExpr.eval_sing, ZFSet.mem_singleton] at u
      exact p ⟨a, b, u⟩
    have g : snd x = zero := by
      apply obj_ext
      intro y
      refine iff_of_false (fun t => ?_) (zero_empty _)
      obtain ⟨a, b, u, _⟩ := RudExpr.mem_overPairs.1 t
      rw [RudExpr.eval_sing, ZFSet.mem_singleton] at u
      exact p ⟨a, b, u⟩
    rw [f, g]
    exact ⟨z, z⟩

theorem field_in {x T : Obj β} (h : T.val.IsTransitive) (z : Mem zero T) (m : Mem x T) (i : ℕ) :
    Mem (field i x) T := by
  induction i generalizing x with
  | zero => exact (projections_in h z m).1
  | succ i ih => exact ih (projections_in h z m).2

theorem level_with_zero (X : Obj β) : ∃ n, Mem X (level n) ∧ Mem (zero (β := β)) (level n) := by
  obtain ⟨i, a⟩ := level_cover X
  obtain ⟨j, b⟩ := level_cover (zero (β := β))
  exact ⟨max i j, level_mono (le_max_left _ _) a, level_mono (le_max_right _ _) b⟩

end OrdinalRecursion.HighOrdinal

end
