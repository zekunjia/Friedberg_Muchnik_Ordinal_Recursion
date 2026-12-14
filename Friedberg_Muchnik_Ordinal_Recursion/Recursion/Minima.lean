module

public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.OrdinalGraphs

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet

universe u
variable {β γ δ : Ordinal.{u}}

def InjectionTarget (β δ : Ordinal.{u}) : Prop :=
  ∃ f, NativeMap β β δ f ∧ Set.InjOn f (Set.Iio β)

def CofinalDomain (β γ δ : Ordinal.{u}) : Prop :=
  δ ≤ γ ∧ ∃ f, NativeMap β δ γ f ∧ ∀ j < γ, ∃ i < δ, j ≤ f i

/-- For a nonzero limit β, the projectum β∗ is the least δ admitting a total injection
from β into δ whose graph is Σ₁-definable over `S_β` with parameters. -/
noncomputable def projectum (β : Ordinal.{u}) : Ordinal.{u} :=
  sInf {δ | InjectionTarget β δ}

/-- For a nonzero limit β and γ ≤ β, the least δ ≤ γ admitting a total cofinal map
from δ into γ whose graph is Σ₁-definable over `S_β` with parameters. -/
noncomputable def recCof (β γ : Ordinal.{u}) : Ordinal.{u} :=
  sInf {δ | CofinalDomain β γ δ}

/-- For a nonzero limit ordinal β, `cf_Σ₁(β)` is the least ordinal δ
admitting a total cofinal `Σ₁(S_β)` map `δ → β`. -/
noncomputable abbrev sigmaOneCof (β : Ordinal.{u}) := recCof β β

/-- For a nonzero limit ordinal β, `cf^β_Σ₁(β∗)` is the least ordinal δ
admitting a total cofinal `Σ₁(S_β)` map `δ → β∗`. -/
noncomputable abbrev projectumCof (β : Ordinal.{u}) := recCof β (projectum β)

noncomputable abbrev CofinalityIndex (β : Ordinal.{u}) := Set.Iio (sigmaOneCof β)

theorem projectum_spec (h : IsSuccLimit β) : InjectionTarget β (projectum β) :=
  csInf_mem (s := {δ | InjectionTarget β δ})
    ⟨β, id, NativeMap.identity h le_rfl, fun _ _ _ _ eq => eq⟩

theorem projectum_min (h : InjectionTarget β δ) : projectum β ≤ δ :=
  csInf_le (s := {δ | InjectionTarget β δ}) ⟨0, fun _ _ => zero_le⟩ h

theorem projectum_le (h : IsSuccLimit β) : projectum β ≤ β := by
  obtain ⟨_, f, _⟩ := projectum_spec h
  exact f.cod

theorem projectum_limit (h : IsSuccLimit β) : IsSuccLimit (projectum β) := by
  obtain ⟨f, hf, inj⟩ := projectum_spec h
  refine Ordinal.isSuccLimit_iff.2 ⟨ne_of_gt (lt_of_le_of_lt (zero_le) (hf.maps 0 h.pos)),
    isSuccPrelimit_iff_succ_lt.2 ?_⟩
  intro a ha
  refine (succ_le_iff.2 ha).lt_of_ne ?_
  intro last
  obtain ⟨z, hz, uz⟩ : ∃ z < β, ∀ i < β, f i = a → i = z := by
    by_cases b : ∃ z < β, f z = a
    · obtain ⟨z, hz, e⟩ := b
      exact ⟨z, hz, fun _ hi r => inj hi hz (r.trans e.symm)⟩
    · exact ⟨0, h.pos, fun i hi e => (b ⟨i, hi, e⟩).elim⟩
  have sk := skip_native h hz
  have g := hf.comp h sk
  have bound : ∀ i < β, f (skip z i) < a := by
    intro i hi
    have hi' := sk.maps i hi
    have le := lt_succ_iff.1 (show f (skip z i) < succ a from last.symm ▸ hf.maps _ hi')
    exact le.lt_of_ne (fun e => skip_avoids z i (uz _ hi' e))
  have smaller : InjectionTarget β a := by
    refine ⟨f ∘ skip z, ⟨le_rfl, ha.le.trans hf.cod, bound, g.native⟩, ?_⟩
    intro i hi j hj e
    exact (skip_strictMono z).injective (inj (sk.maps i hi) (sk.maps j hj) e)
  exact (not_le_of_gt ha) (projectum_min smaller)

theorem recCof_spec (h : IsSuccLimit β) (b : γ ≤ β) :
    CofinalDomain β γ (recCof β γ) :=
  csInf_mem (s := {δ | CofinalDomain β γ δ})
    ⟨γ, le_rfl, id, NativeMap.identity h b, fun j hj => ⟨j, hj, le_rfl⟩⟩

theorem recCof_min (a : CofinalDomain β γ δ) : recCof β γ ≤ δ :=
  csInf_le (s := {δ | CofinalDomain β γ δ}) ⟨0, fun _ _ => zero_le⟩ a

/-- Allowing cofinal maps from any δ ≤ β gives the same least domain as requiring δ ≤ γ. -/
theorem recCof_isLeast (h : IsSuccLimit β) (b : γ ≤ β) :
    IsLeast {δ | δ ≤ β ∧ ∃ f, NativeMap β δ γ f ∧ ∀ j < γ, ∃ i < δ, j ≤ f i}
      (recCof β γ) := by
  obtain ⟨le, map⟩ := recCof_spec h b
  refine ⟨⟨le.trans b, map⟩, ?_⟩
  intro δ witness
  rcases le_total δ γ with a | a
  · exact recCof_min ⟨a, witness.2⟩
  · exact le.trans a

theorem recCof_limit (h : IsSuccLimit β) (b : γ ≤ β) (l : IsSuccLimit γ) :
    IsSuccLimit (recCof β γ) := by
  obtain ⟨le, f, hf, cof⟩ := recCof_spec h b
  obtain ⟨i, hi, _⟩ := cof 0 l.pos
  refine Ordinal.isSuccLimit_iff.2 ⟨ne_of_gt (lt_of_le_of_lt (zero_le) hi),
    isSuccPrelimit_iff_succ_lt.2 ?_⟩
  intro a ha
  refine (succ_le_iff.2 ha).lt_of_ne ?_
  intro last
  have smaller : CofinalDomain β γ a := by
    refine ⟨ha.le.trans le, f, hf.restrict h ha.le, ?_⟩
    intro j hj
    obtain ⟨k, hk, ge⟩ := cof (max j (succ (f a))) (max_lt hj (l.succ_lt (hf.maps a ha)))
    have ne : k ≠ a := by
      rintro rfl
      exact (not_le_of_gt (lt_succ (f k))) ((le_max_right _ _).trans ge)
    have ka : k ≤ a := lt_succ_iff.1 (last.symm ▸ hk)
    exact ⟨k, ka.lt_of_ne ne, (le_max_left _ _).trans ge⟩
  exact (not_le_of_gt ha) (recCof_min smaller)

theorem sigmaOneCof_le (h : IsSuccLimit β) : sigmaOneCof β ≤ β := (recCof_spec h le_rfl).1

theorem projectumCof_le (h : IsSuccLimit β) : projectumCof β ≤ projectum β :=
  (recCof_spec h (projectum_le h)).1

theorem sigmaOneCof_limit (h : IsSuccLimit β) : IsSuccLimit (sigmaOneCof β) :=
  recCof_limit h le_rfl h

theorem projectumCof_limit (h : IsSuccLimit β) : IsSuccLimit (projectumCof β) :=
  recCof_limit h (projectum_le h) (projectum_limit h)

def Collection (β : Ordinal.{u}) : Prop :=
  ∀ E, Native2 (@Mem β) E → ∀ a : Obj β, (∀ x, Mem x a → ∃ y, E x y) →
    ∃ b : Obj β, ∀ x, Mem x a → ∃ y, Mem y b ∧ E x y

theorem sigmaOneCof_eq_of_collection (h : IsSuccLimit β) (hc : Collection β) :
    sigmaOneCof β = β := by
  refine (sigmaOneCof_le h).eq_or_lt.resolve_right ?_
  intro t
  obtain ⟨_, f, hf, cof⟩ := recCof_spec h (γ := β) le_rfl
  have rows : ∀ x, Mem x (point h t) → ∃ y, Graph (sigmaOneCof β) f x y := by
    intro x hx
    obtain ⟨i, hi, a⟩ := mem_toZFSet_iff.1 (show x.val ∈ (sigmaOneCof β).toZFSet from hx)
    exact ⟨point h (hf.maps i hi), i, hi, a, rfl⟩
  obtain ⟨b, hb⟩ := hc _ hf.native (point h t) rows
  obtain ⟨j, hj, bd⟩ := internal_bound h b
  obtain ⟨i, hi, ge⟩ := cof j hj
  obtain ⟨y, hy, k, _, a, e⟩ := hb (point h (hi.trans t)) ((point_mem h _ _).2 hi)
  have eq : k = i := toZFSet_injective a
  subst k
  exact (not_lt_of_ge ge) (bd _ (by rw [e]; exact hy))

def CofBelow (β : Ordinal.{u}) : Prop := sigmaOneCof β < projectum β ∧ projectumCof β < projectum β

theorem low_iff (h : IsSuccLimit β) :
    CofBelow β ↔ ¬ (projectum β ≤ sigmaOneCof β ∨ projectumCof β = projectum β) := by
  rw [not_or, not_le, CofBelow]
  exact and_congr_right fun _ => ⟨ne_of_lt, (projectumCof_le h).lt_of_ne⟩

theorem CofBelow.not_collection (h : IsSuccLimit β) (l : CofBelow β) : ¬ Collection β := by
  intro hc
  exact (not_le_of_gt l.1) ((projectum_le h).trans_eq (sigmaOneCof_eq_of_collection h hc).symm)

theorem CofBelow.omega_lt (h : IsSuccLimit β) (l : CofBelow β) : ω < projectum β :=
  (omega0_le_of_isSuccLimit (sigmaOneCof_limit h)).trans_lt l.1

end OrdinalRecursion
