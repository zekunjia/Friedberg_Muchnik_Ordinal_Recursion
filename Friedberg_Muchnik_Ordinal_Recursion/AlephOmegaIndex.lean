module

public import Friedberg_Muchnik_Ordinal_Recursion.AlephOmegaReflection
import Mathlib.Data.Set.Finite.Range

namespace OrdinalRecursion.AlephOmega

@[expose] public section

open Ordinal Order ZFSet

universe u

variable {β : Ordinal.{u}} {G x y : Obj β}

noncomputable def idx (h : IsSuccLimit β) (n : ℕ) : Obj β :=
  point h ((natCast_lt_omega0 n).trans_le (omega0_le_of_isSuccLimit h))

noncomputable def value (h : IsSuccLimit β) (b : alpha < β) (n : ℕ) : Obj β :=
  point h ((seq_below n).trans b)

def Entry (h : IsSuccLimit β) (b : alpha < β) (G x y : Obj β) : Prop :=
  InfiniteCard h b y ∧ ((x = idx h 0 ∧ y = value h b 0) ∨
    ∃ i, Mem i x ∧ ∃ z, Mem z y ∧ RowAt G i z ∧ SuccessorGraph i x ∧
      ∀ t, Mem t y → InfiniteCard h b t → ¬ Mem z t)

def Trace (h : IsSuccLimit β) (b : alpha < β) (G : Obj β) : Prop :=
  ∀ x, Mem x (value h b 0) → ∀ y, Mem y (point h b) → RowAt G x y → Entry h b G x y

theorem value_mem (h : IsSuccLimit β) (b : alpha < β) (m n : ℕ) :
    Mem (value h b m) (value h b n) ↔ m < n :=
  (point_mem h _ _).trans seq_mono.lt_iff_lt

theorem value_card (h : IsSuccLimit β) (b : alpha < β) (n : ℕ) :
    InfiniteCard h b (value h b n) := (card_iff h b).mpr ⟨n, rfl⟩

theorem idx_next (h : IsSuccLimit β) (n : ℕ) :
    SuccessorGraph x (idx h (n+1)) ↔ x = idx h n := by
  constructor
  · intro p
    obtain ⟨i, _, rfl⟩ := (cut_iff h ((natCast_lt_omega0 (n+1)).trans_le
      (omega0_le_of_isSuccLimit h)).le x).mp p.1
    have e := (successor_iff _ _).mp p
    change insert i.toZFSet i.toZFSet = ((n+1 : ℕ) : Ordinal.{u}).toZFSet at e
    rw [← toZFSet_add_one, Nat.cast_succ, toZFSet_injective.eq_iff,
      ← succ_eq_add_one, ← succ_eq_add_one] at e
    exact (point_eq h _ _).mpr (succ_injective e)
  · rintro rfl
    rw [successor_iff]
    change insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet =
      ((n+1 : ℕ) : Ordinal.{u}).toZFSet
    rw [Nat.cast_succ, toZFSet_add_one]

theorem trace_value (h : IsSuccLimit β) (b : alpha < β) (t : Trace h b G)
    {n : ℕ} (a : Cut alpha y) (r : RowAt G (idx h n) y) : y = value h b n := by
  induction n generalizing y with
  | zero =>
    rcases (t _ ((point_mem h _ _).mpr (natCast_lt_omega0 0)) _ a r).2 with ⟨_, eq⟩ | ⟨i, m, _⟩
    · exact eq
    · have e : (idx h 0).val = ∅ := by simp [idx, point]
      exact (notMem_empty _ (e ▸ m : i.val ∈ (∅ : ZFSet))).elim
  | succ n ih =>
    obtain ⟨c, p⟩ := t _ ((point_mem h _ _).mpr (natCast_lt_omega0 (n+1))) _ a r
    rcases p with ⟨eq, _⟩ | ⟨i, _, z, m, row, j, least⟩
    · have bad := (point_eq h _ _).mp eq
      simp at bad
    · obtain rfl := (idx_next h n).mp j
      obtain ⟨k, e⟩ := (card_iff h b).mp c
      obtain rfl : y = value h b k := Subtype.ext e.symm
      have q := (cut_iff h ((seq_below k).trans b).le z).mp m
      obtain ⟨δ, d, rfl⟩ := q
      have ez := ih ((cut_point h _).mpr (d.trans (seq_below k))) row
      rw [ez] at m least
      have nk := (value_mem h b _ _).mp m
      have le : k ≤ n+1 := le_of_not_gt fun g =>
        least _ ((value_mem h b _ _).mpr g) (value_card h b _)
          ((value_mem h b _ _).mpr (Nat.lt_succ_self n))
      exact congrArg (value h b) (le_antisymm le nk)

theorem finite_rows (h : IsSuccLimit β) (b : alpha < β) (n : ℕ) :
    ∃ G, Mem G (space h b) ∧
      ∀ x y, RowAt G x y ↔ ∃ m ≤ n, x = idx h m ∧ y = value h b m := by
  let row (i : ℕ) := ZFSet.pair (i : Ordinal.{u}).toZFSet (sequence i).toZFSet
  have sub : row '' Set.Iic n ⊆ (S alpha : Set ZFSet.{u}) := by
    rintro _ ⟨i, _, rfl⟩
    exact pair_mem_S ((toZFSet_mem_S alpha_limit).mpr ((natCast_lt_omega0 i).trans omega_lt_alpha))
      ((toZFSet_mem_S alpha_limit).mpr (seq_below i))
  have fin : (row '' Set.Iic n).Finite := by
    apply (Set.finite_range (fun k : Fin (n+1) => row k.val)).subset
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
  obtain ⟨D, m, e⟩ := (S_rudClosed alpha).realize_finite (empty_mem_S alpha_limit)
    fin sub
  refine ⟨⟨D, S_mono b.le m⟩, m, fun x y => ?_⟩
  unfold RowAt Mem
  rw [orderedObj_val]
  change ZFSet.pair x.val y.val ∈ (D : Set ZFSet) ↔ _
  rw [e]
  constructor
  · rintro ⟨k, le, f⟩
    obtain ⟨a, c⟩ := pair_inj.mp f
    exact ⟨k, le, Subtype.ext a.symm, Subtype.ext c.symm⟩
  · rintro ⟨k, le, rfl, rfl⟩
    exact ⟨k, le, rfl⟩

theorem finite_trace (h : IsSuccLimit β) (b : alpha < β) (n : ℕ) :
    ∃ G, Mem G (space h b) ∧ Trace h b G ∧ RowAt G (idx h n) (value h b n) := by
  obtain ⟨G, m, r⟩ := finite_rows h b n
  refine ⟨G, m, ?_, (r _ _).mpr ⟨n, le_rfl, rfl, rfl⟩⟩
  intro x _ y _ p
  obtain ⟨i, hi, rfl, rfl⟩ := (r x y).mp p
  refine ⟨value_card h b i, ?_⟩
  cases i with
  | zero => exact .inl ⟨rfl, rfl⟩
  | succ i =>
    have j := (idx_next h i).mpr rfl
    refine .inr ⟨_, j.1, _, (value_mem h b _ _).mpr (Nat.lt_succ_self i),
      (r _ _).mpr ⟨i, Nat.le_of_succ_le hi, rfl, rfl⟩, j, ?_⟩
    intro t ht c v
    obtain ⟨k, e⟩ := (card_iff h b).mp c
    obtain rfl : t = value h b k := Subtype.ext e.symm
    exact ((value_mem h b _ _).mp ht).not_ge ((value_mem h b _ _).mp v)

end
end OrdinalRecursion.AlephOmega
