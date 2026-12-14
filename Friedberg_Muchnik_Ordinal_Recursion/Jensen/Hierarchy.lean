module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Covers
public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Finite
public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Rank

namespace OrdinalRecursion

@[expose] public section

universe u

open Order ZFSet
open scoped Ordinal

variable {α β γ : Ordinal.{u}} {x y : ZFSet.{u}}

/-- Jensen's hierarchy starts at ∅, closes `J α ∪ {J α}` under rudimentary functions
at successor stages and takes unions at limits. -/
noncomputable def J (α : Ordinal.{u}) : ZFSet.{u} :=
  ⋃ a : Set.Iio α, rudClosure (J a ∪ {J a})
termination_by α
decreasing_by exact a.property

theorem mem_J_iff : x ∈ J α ↔ ∃ a < α, x ∈ rudClosure (J a ∪ {J a}) := by
  rw [J]
  simp

@[simp] theorem J_zero : J (0 : Ordinal.{u}) = ∅ := by
  ext x
  simp [mem_J_iff]

theorem J_mem_J (h : α < β) : J α ∈ J β :=
  mem_J_iff.mpr ⟨α, h, subset_rudClosure _ (mem_union.mpr (.inr (mem_singleton.mpr rfl)))⟩

theorem J_mono (h : α ≤ β) : J α ⊆ J β := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := mem_J_iff.mp hx
  exact mem_J_iff.mpr ⟨a, ha.trans_le h, hx⟩

private theorem J_generators_mono (h : α ≤ β) : J α ∪ {J α} ⊆ J β ∪ {J β} := by
  obtain rfl | h := h.eq_or_lt
  · exact le_rfl
  intro x hx
  apply mem_union.mpr
  left
  rcases mem_union.mp hx with hx | hx
  · exact J_mono h.le hx
  · rw [mem_singleton.mp hx]
    exact J_mem_J h

theorem J_succ (α : Ordinal.{u}) : J (α + 1) = rudClosure (J α ∪ {J α}) := by
  ext x
  rw [mem_J_iff]
  constructor
  · rintro ⟨a, ha, hx⟩
    exact rudClosure_mono (J_generators_mono (lt_succ_iff.mp ha)) hx
  · exact fun hx => ⟨α, lt_succ α, hx⟩

theorem J_limit (h : IsSuccLimit α) : J α = ⋃ a : Set.Iio α, J a := by
  ext x
  rw [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨a, ha, hx⟩ := mem_J_iff.mp hx
    exact ⟨⟨a + 1, h.succ_lt ha⟩, (J_succ a).symm ▸ hx⟩
  · rintro ⟨a, hx⟩
    exact J_mono a.property.le hx

private theorem generators_transitive (h : x.IsTransitive) : (x ∪ {x}).IsTransitive := by
  intro y hy z hz
  apply mem_union.mpr
  left
  rcases mem_union.mp hy with hy | hy
  · exact h.mem_trans hz hy
  · rwa [mem_singleton.mp hy] at hz

theorem J_transitive (α : Ordinal.{u}) : (J α).IsTransitive := by
  rw [J]
  exact .iUnion fun a => rudClosure_transitive (generators_transitive (J_transitive a))
termination_by α
decreasing_by exact a.property

theorem J_rudClosed (α : Ordinal.{u}) : RudClosed (J α) := by
  intro n e v hv
  obtain ⟨i⟩ := e.hasVar
  obtain ⟨a, ha, _⟩ := mem_J_iff.mp (hv i)
  let : Nonempty (Set.Iio α) := ⟨⟨a, ha⟩⟩
  have hm : Monotone (fun a : Set.Iio α => rudClosure (J a ∪ {J a})) :=
    fun _ _ h => rudClosure_mono (J_generators_mono h)
  rw [J] at hv ⊢
  obtain ⟨k, hk⟩ := common_stage hm hv
  exact mem_iUnion.mpr ⟨k, rudClosed_rudClosure _ e v hk⟩

@[simp] theorem J_mem_J_iff : J α ∈ J β ↔ α < β :=
  ⟨fun h => lt_of_not_ge (fun h' => mem_irrefl _ (J_mono h' h)), J_mem_J⟩

@[simp] theorem J_subset_J_iff : J α ⊆ J β ↔ α ≤ β :=
  ⟨fun h => le_of_not_gt (fun h' => mem_irrefl _ (h (J_mem_J h'))), J_mono⟩

theorem empty_mem_J (h : 0 < α) : (∅ : ZFSet) ∈ J α := by
  rw [← J_zero]
  exact J_mem_J h

theorem singleton_mem_J (hx : x ∈ J α) : ({x} : ZFSet) ∈ J α :=
  (J_rudClosed α).singleton hx

theorem union_mem_J (hx : x ∈ J α) (hy : y ∈ J α) : x ∪ y ∈ J α :=
  (J_rudClosed α).union hx hy

theorem pair_mem_J (hx : x ∈ J α) (hy : y ∈ J α) : ZFSet.pair x y ∈ J α :=
  (J_rudClosed α).pair hx hy

/-- For a nonzero limit β, `S β` is the Jensen level `J α` with `ω * α = β`. -/
noncomputable def S (β : Ordinal.{u}) : ZFSet.{u} := J (β / ω)

theorem omega0_mul_div_of_limit (h : IsSuccLimit β) : ω * (β / ω) = β :=
  Ordinal.div_mul_cancel Ordinal.omega0_ne_zero
    (Ordinal.isSuccPrelimit_iff_omega0_dvd.mp h.isSuccPrelimit)

theorem div_omega0_pos_of_limit (h : IsSuccLimit β) : 0 < β / ω :=
  (Ordinal.div_pos Ordinal.omega0_ne_zero).mpr (Ordinal.omega0_le_of_isSuccLimit h)

theorem existsUnique_level (h : IsSuccLimit β) :
    ∃! α : Ordinal, 0 < α ∧ ω * α = β := by
  refine ⟨β / ω, ⟨div_omega0_pos_of_limit h, omega0_mul_div_of_limit h⟩, ?_⟩
  rintro γ ⟨_, rfl⟩
  exact (Ordinal.mul_div_cancel γ Ordinal.omega0_ne_zero).symm

@[simp] theorem S_omega0_mul (α : Ordinal.{u}) : S (ω * α) = J α := by
  rw [S, Ordinal.mul_div_cancel α Ordinal.omega0_ne_zero]

theorem S_mono (h : α ≤ β) : S α ⊆ S β :=
  J_mono (Ordinal.div_le_left h ω)

theorem S_transitive (β : Ordinal.{u}) : (S β).IsTransitive := J_transitive _

theorem S_rudClosed (β : Ordinal.{u}) : RudClosed (S β) := J_rudClosed _

theorem empty_mem_S (h : IsSuccLimit β) : (∅ : ZFSet) ∈ S β :=
  empty_mem_J (div_omega0_pos_of_limit h)

theorem singleton_mem_S (hx : x ∈ S β) : ({x} : ZFSet) ∈ S β :=
  (S_rudClosed β).singleton hx

theorem union_mem_S (hx : x ∈ S β) (hy : y ∈ S β) : x ∪ y ∈ S β :=
  (S_rudClosed β).union hx hy

theorem pair_mem_S (hx : x ∈ S β) (hy : y ∈ S β) : ZFSet.pair x y ∈ S β :=
  (S_rudClosed β).pair hx hy

theorem rank_J_le (α : Ordinal.{u}) : (J α).rank ≤ ω * α := by
  refine rank_le_iff.mpr ?_
  intro x hx
  obtain ⟨a, ha, hx⟩ := mem_J_iff.mp hx
  have h : ∀ y ∈ J a ∪ {J a}, y.rank ≤ ω * a := by
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · exact (rank_lt_of_mem hy).le.trans (rank_J_le a)
    · rw [mem_singleton.mp hy]
      exact rank_J_le a
  have h' := rank_lt_of_mem_rudClosure h hx
  rw [← mul_add_one] at h'
  exact h'.trans_le ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).monotone
    (succ_le_iff.mpr ha))
termination_by α
decreasing_by all_goals exact ha

theorem add_natCast_mem_J (h : γ.toZFSet ∈ J α) (n : ℕ) :
    (γ + n).toZFSet ∈ J α := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Ordinal.toZFSet_add_one]
    exact (J_rudClosed α).insert ih ih

theorem ordinals_J (α : Ordinal.{u}) :
    (J α).sep IsOrdinal = (ω * α).toZFSet := by
  ext x
  rw [mem_sep]
  constructor
  · rintro ⟨hx, h⟩
    exact Ordinal.mem_toZFSet_iff.mpr
      ⟨x.rank, (rank_lt_of_mem hx).trans_le (rank_J_le α), h.toZFSet_rank_eq⟩
  · intro hx
    refine ⟨?_, (isOrdinal_toZFSet _).mem hx⟩
    obtain ⟨ξ, hξ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    have hdiv := (Ordinal.lt_mul_iff_div_lt Ordinal.omega0_ne_zero).mp hξ
    have h := (J_rudClosed α).ordinals (J_mem_J hdiv)
    rw [ordinals_J (ξ / ω)] at h
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt ξ Ordinal.omega0_ne_zero)
    have hs := add_natCast_mem_J h n
    rw [← hn, Ordinal.div_add_mod] at hs
    exact hs
termination_by α
decreasing_by exact hdiv

theorem toZFSet_mem_J : γ.toZFSet ∈ J α ↔ γ < ω * α := by
  rw [← Ordinal.toZFSet_mem_toZFSet_iff, ← ordinals_J, mem_sep]
  exact (and_iff_left (isOrdinal_toZFSet _)).symm

@[simp] theorem rank_J (α : Ordinal.{u}) : (J α).rank = ω * α := by
  apply le_antisymm (rank_J_le α)
  have h := rank_mono (sep_subset (x := J α) (p := IsOrdinal))
  rwa [ordinals_J, Ordinal.rank_toZFSet] at h

theorem ordinals_S (h : IsSuccLimit β) : (S β).sep IsOrdinal = β.toZFSet := by
  rw [S, ordinals_J, omega0_mul_div_of_limit h]

theorem toZFSet_mem_S (h : IsSuccLimit β) : γ.toZFSet ∈ S β ↔ γ < β := by
  rw [S, toZFSet_mem_J, omega0_mul_div_of_limit h]

theorem rank_S (h : IsSuccLimit β) : (S β).rank = β := by
  rw [S, rank_J, omega0_mul_div_of_limit h]

theorem hereditarilyFinite_mem_J (h : 0 < α) (hx : HereditarilyFinite x) : x ∈ J α :=
  (J_rudClosed α).hereditarilyFinite (empty_mem_J h) hx

theorem hereditarilyFinite_mem_S (h : IsSuccLimit β) (hx : HereditarilyFinite x) : x ∈ S β :=
  (S_rudClosed β).hereditarilyFinite (empty_mem_S h) hx

theorem mem_J_one_iff : x ∈ J 1 ↔ HereditarilyFinite x := by
  refine ⟨fun h => hereditarilyFinite_of_rank_lt ?_, hereditarilyFinite_mem_J zero_lt_one⟩
  simpa only [rank_J, mul_one] using rank_lt_of_mem h

theorem hereditarilyFinite_iff_rank_lt : HereditarilyFinite x ↔ x.rank < ω := by
  refine ⟨fun h => ?_, hereditarilyFinite_of_rank_lt⟩
  simpa only [rank_J, mul_one] using rank_lt_of_mem (mem_J_one_iff.mpr h)

theorem generators_mem_J_succ (α : Ordinal.{u}) : J α ∪ {J α} ∈ J (α + 1) :=
  union_mem_J (J_mem_J (lt_succ α)) (singleton_mem_J (J_mem_J (lt_succ α)))

theorem transitive_cover_J (hx : x ∈ J α) : HasTransitiveCover (J α) x := by
  obtain ⟨a, ha, hx⟩ := mem_J_iff.mp hx
  have ht := generators_transitive (J_transitive a)
  have hm := generators_mem_J_succ a
  rw [J_succ] at hm
  obtain ⟨t, htm, ht', hx'⟩ := rudClosure_cover ht hm hx
  exact ⟨t, mem_J_iff.mpr ⟨a, ha, htm⟩, ht', hx'⟩

theorem tuple_cover_J (h : 0 < α) {n : ℕ} {v : Fin n → ZFSet.{u}}
    (hv : ∀ i, v i ∈ J α) : ∃ t ∈ J α, t.IsTransitive ∧ ∀ i, v i ∈ t :=
  (J_rudClosed α).tuple_cover (empty_mem_J h) fun i => transitive_cover_J (hv i)

theorem tuple_cover_S (h : IsSuccLimit β) {n : ℕ} {v : Fin n → ZFSet.{u}}
    (hv : ∀ i, v i ∈ S β) : ∃ t ∈ S β, t.IsTransitive ∧ ∀ i, v i ∈ t :=
  tuple_cover_J (div_omega0_pos_of_limit h) hv

end

end OrdinalRecursion
