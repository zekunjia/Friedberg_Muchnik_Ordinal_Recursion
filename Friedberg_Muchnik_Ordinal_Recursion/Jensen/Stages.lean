module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Generator

namespace OrdinalRecursion

@[expose] public section

universe u

open Ordinal Order ZFSet

variable {α β γ ν τ : Ordinal.{u}} {x : ZFSet.{u}}

noncomputable def C (ν : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn (motive := fun _ => ZFSet.{u}) ν ∅ (fun _ => CPlus)
    fun δ _ ih => ⋃ i : Set.Iio δ, ih i i.property

@[simp] theorem C_zero : C (0 : Ordinal.{u}) = ∅ := by
  rw [C, Ordinal.limitRecOn_zero]

theorem C_succ (ν : Ordinal.{u}) : C (ν + 1) = CPlus (C ν) := by
  rw [C, Ordinal.limitRecOn_add_one]
  rfl

theorem C_limit (h : IsSuccLimit ν) : C ν = ⋃ i : Set.Iio ν, C i := by
  rw [C, Ordinal.limitRecOn_limit _ _ _ _ h]
  rfl

theorem C_transitive (ν : Ordinal.{u}) : (C ν).IsTransitive := by
  induction ν using Ordinal.limitRecOn with
  | zero => rw [C_zero]; exact isTransitive_empty
  | add_one ν ih => rw [C_succ]; exact CPlus_transitive ih
  | limit ν h ih =>
    rw [C_limit h]
    exact .iUnion fun i => ih i i.property

theorem C_mono (h : α ≤ β) : C α ⊆ C β := by
  induction β using Ordinal.limitRecOn with
  | zero => rw [nonpos_iff_eq_zero.mp h]
  | add_one β ih =>
    obtain rfl | ht := h.eq_or_lt
    · exact le_rfl
    rw [C_succ]
    exact fun _ hx => subset_CPlus _ (ih (lt_succ_iff.mp ht) hx)
  | limit β hl _ =>
    obtain rfl | ht := h.eq_or_lt
    · exact le_rfl
    rw [C_limit hl]
    exact subset_iUnion (fun i : Set.Iio β => C i) ⟨α, ht⟩

theorem C_mem_C_succ (ν : Ordinal.{u}) : C ν ∈ C (ν + 1) := by
  rw [C_succ]
  exact mem_CPlus _

@[simp] theorem C_mem_C_iff : C α ∈ C β ↔ α < β := by
  constructor
  · exact fun h => lt_of_not_ge fun hge => mem_irrefl _ (C_mono hge h)
  · exact fun h => C_mono (succ_le_iff.mpr h) (C_mem_C_succ α)

@[simp] theorem C_subset_C_iff : C α ⊆ C β ↔ α ≤ β :=
  ⟨fun h => le_of_not_gt fun hgt => mem_irrefl _ (h (C_mem_C_iff.mpr hgt)), C_mono⟩

theorem C_add_natCast (ν : Ordinal.{u}) (n : ℕ) : C (ν + n) = CPlus^[n] (C ν) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, C_succ, ih, Function.iterate_succ_apply']

theorem C_add_omega0 (ν : Ordinal.{u}) :
    C (ν + ω) = rudClosure (C ν ∪ {C ν}) := by
  rw [C_limit (isSuccLimit_add _ isSuccLimit_omega0), ← iUnion_CPlus]
  ext x
  rw [mem_iUnion, mem_iUnion]
  constructor
  · rintro ⟨i, hx⟩
    obtain ⟨d, hd, hi⟩ := (Ordinal.lt_add_iff omega0_ne_zero).mp i.property
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hd
    exact ⟨n, (C_add_natCast ν n) ▸ C_mono hi hx⟩
  · rintro ⟨n, hx⟩
    rw [← C_add_natCast] at hx
    exact ⟨⟨ν + n, (add_lt_add_iff_left ν).mpr (natCast_lt_omega0 n)⟩, hx⟩

@[simp] theorem C_omega0_mul (α : Ordinal.{u}) : C (ω * α) = J α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one α ih => rw [mul_add_one, C_add_omega0, ih, J_succ]
  | limit α hl ih =>
    rw [C_limit (isSuccLimit_mul_right omega0_pos hl), J_limit hl]
    ext x
    rw [mem_iUnion, mem_iUnion]
    constructor
    · rintro ⟨i, hx⟩
      obtain ⟨j, hj, hij⟩ := (lt_mul_iff_of_isSuccLimit hl).mp i.property
      exact ⟨⟨j, hj⟩, (ih j hj) ▸ C_mono hij.le hx⟩
    · rintro ⟨j, hx⟩
      rw [← ih j j.property] at hx
      exact ⟨⟨ω * j.val, (isNormal_mul_right omega0_pos).strictMono j.property⟩, hx⟩

theorem C_eq_S (h : IsSuccLimit β) : C β = S β := by
  rw [S, ← C_omega0_mul, omega0_mul_div_of_limit h]

theorem S_eq_iUnion_C (h : IsSuccLimit β) : S β = ⋃ ν : Set.Iio β, C ν := by
  rw [← C_eq_S h, C_limit h]

theorem C_mem_S (h : IsSuccLimit β) : C ν ∈ S β ↔ ν < β := by
  rw [← C_eq_S h, C_mem_C_iff]

noncomputable def stageHistory (τ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range fun i : Set.Iio τ => ZFSet.pair i.val.toZFSet (C i)

theorem mem_stageHistory : x ∈ stageHistory τ ↔
    ∃ ν < τ, x = ZFSet.pair ν.toZFSet (C ν) := by
  rw [stageHistory, mem_range]
  exact ⟨fun ⟨i, he⟩ => ⟨i.val, i.property, he.symm⟩,
    fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he.symm⟩⟩

theorem pair_mem_stageHistory :
    ZFSet.pair ν.toZFSet x ∈ stageHistory τ ↔ ν < τ ∧ x = C ν := by
  simp [mem_stageHistory, pair_inj, toZFSet_injective.eq_iff]

@[simp] theorem stageHistory_zero : stageHistory (0 : Ordinal.{u}) = ∅ := by
  ext
  simp [mem_stageHistory]

theorem stageHistory_succ (τ : Ordinal.{u}) :
    stageHistory (τ + 1) = insert (ZFSet.pair τ.toZFSet (C τ)) (stageHistory τ) := by
  ext x
  rw [mem_stageHistory, mem_insert_iff, mem_stageHistory]
  constructor
  · rintro ⟨ν, hν, rfl⟩
    rcases (lt_succ_iff.mp hν).eq_or_lt with rfl | h
    · exact .inl rfl
    · exact .inr ⟨ν, h, rfl⟩
  · rintro (rfl | ⟨ν, h, rfl⟩)
    · exact ⟨τ, lt_succ τ, rfl⟩
    · exact ⟨ν, h.trans (lt_succ τ), rfl⟩

end

end OrdinalRecursion
