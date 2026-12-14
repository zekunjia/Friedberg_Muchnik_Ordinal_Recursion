module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.OrderSeries

namespace OrdinalRecursion.OrderCode

@[expose] public section

universe u

open Order Ordinal ZFSet

variable {α β ν : Ordinal.{u}} {x y : ZFSet.{u}}

noncomputable def domain (ν : Ordinal.{u}) : ZFSet.{u} := carrier (graph ν)

theorem domain_mono (h : α ≤ β) : domain α ⊆ domain β := carrier_mono (graph_mono h)

theorem domain_mem_succ (ν : Ordinal.{u}) : domain ν ∈ domain (ν + 1) := by
  rw [domain, domain, graph_succ]
  exact (graph_ordered ν).advance_spec.2.2.1

theorem domain_limit (h : IsSuccLimit ν) :
    x ∈ domain ν ↔ ∃ ξ < ν, x ∈ domain ξ := carrier_limit h

theorem domain_block :
    x ∈ domain (ν + ω) ↔ ∃ n : ℕ, x ∈ domain (ν + n) := by
  rw [domain_limit (isSuccLimit_add _ isSuccLimit_omega0)]
  constructor
  · rintro ⟨ξ, hξ, hx⟩
    obtain ⟨d, hd, hle⟩ := (Ordinal.lt_add_iff omega0_ne_zero).mp hξ
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hd
    exact ⟨n, domain_mono hle hx⟩
  · rintro ⟨n, hx⟩
    exact ⟨_, (add_lt_add_iff_left ν).mpr (natCast_lt_omega0 n), hx⟩

theorem domain_basis (ν : Ordinal.{u}) :
    ∀ i : Fin 7, ∀ x ∈ domain ν, ∀ y ∈ domain ν,
      (FamilyBasis.basisExpr i).eval ![x, y] ∈ domain (ν + 1) := by
  unfold domain
  rw [graph_succ]
  exact (graph_ordered ν).advance_spec.2.2.2

theorem domain_block_closed (ν : Ordinal.{u}) : RudClosed (domain (ν + ω)) := by
  apply FamilyBasis.rudClosed_iff.mpr
  intro i x y hx hy
  obtain ⟨m, hm⟩ := domain_block.mp hx
  obtain ⟨n, hn⟩ := domain_block.mp hy
  have h₁ := domain_mono ((add_le_add_iff_left ν).mpr (Nat.cast_le.mpr (le_max_left m n))) hm
  have h₂ := domain_mono ((add_le_add_iff_left ν).mpr (Nat.cast_le.mpr (le_max_right m n))) hn
  refine domain_block.mpr ⟨max m n + 1, ?_⟩
  rw [Nat.cast_succ, ← add_assoc]
  exact domain_basis _ i x h₁ y h₂

theorem domain_add_omega0 (ν : Ordinal.{u}) :
    domain (ν + ω) = rudClosure (domain ν ∪ {domain ν}) := by
  let T := rudClosure (domain ν ∪ {domain ν})
  have hc : RudClosed T := rudClosed_rudClosure _
  have h (n : ℕ) : domain (ν + n) ∈ T ∧ domain (ν + n) ⊆ T := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact ⟨subset_rudClosure _ (mem_union.mpr (.inr (mem_singleton.mpr rfl))),
        fun _ hx => subset_rudClosure _ (mem_union.mpr (.inl hx))⟩
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, domain, graph_succ]
      exact (graph_ordered _).advance_bound hc ih.1 ih.2
  apply le_antisymm
  · intro z hz
    obtain ⟨n, hn⟩ := domain_block.mp hz
    exact (h n).2 hn
  · refine rudClosure_minimal ?_ (domain_block_closed _)
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · exact domain_mono le_self_add hz
    · rw [mem_singleton.mp hz]
      exact domain_mono ((add_le_add_iff_left ν).mpr one_lt_omega0.le) (domain_mem_succ ν)

theorem domain_omega0_mul (α : Ordinal.{u}) : domain (ω * α) = J α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [mul_zero, domain, graph_zero, J_zero]
    ext
    simp
  | add_one α ih => rw [mul_add_one, domain_add_omega0, ih, J_succ]
  | limit α hl ih =>
    rw [J_limit hl]
    ext z
    rw [domain_limit (isSuccLimit_mul_right omega0_pos hl), mem_iUnion]
    constructor
    · rintro ⟨ξ, hξ, hz⟩
      obtain ⟨j, hj, hle⟩ := (lt_mul_iff_of_isSuccLimit hl).mp hξ
      exact ⟨⟨j, hj⟩, (ih j hj) ▸ domain_mono hle.le hz⟩
    · rintro ⟨j, hz⟩
      rw [← ih j j.property] at hz
      exact ⟨ω * j.val, (isNormal_mul_right omega0_pos).strictMono j.property, hz⟩

theorem domain_eq_S (h : IsSuccLimit β) : domain β = S β := by
  rw [S, ← domain_omega0_mul, omega0_mul_div_of_limit h]

theorem mem_domain_iff (h : IsSuccLimit β) : x ∈ carrier (graph β) ↔ x ∈ S β :=
  iff_of_eq (congrArg (fun t : ZFSet.{u} => x ∈ t) (domain_eq_S h))

theorem graph_mem_S (h : IsSuccLimit β) (hν : ν < β) : graph ν ∈ S β :=
  Auxiliary.value_mem_S _ h hν

theorem exists_order_segment (h : IsSuccLimit β) (x : Obj β) :
    ∃ ν < β, x.val ∈ carrier (graph ν) :=
  (carrier_limit h).mp ((mem_domain_iff h).mpr x.property)

theorem least (h : IsSuccLimit β) (p : Obj β → Prop) (hp : ∃ x, p x) :
    ∃ x, p x ∧ ∀ y, p y → ZFSet.pair x.val y.val ∈ graph β := by
  obtain ⟨x, hx⟩ := hp
  let q := fun z => ∃ y : Obj β, y.val = z ∧ p y
  obtain ⟨_, _, ⟨a, rfl, ha⟩, hm⟩ := (graph_ordered β).least q
    ⟨_, (mem_domain_iff h).mpr x.property, x, rfl, hx⟩
  exact ⟨a, ha, fun y hy => hm _ ((mem_domain_iff h).mpr y.property) ⟨y, rfl, hy⟩⟩

end

end OrdinalRecursion.OrderCode
