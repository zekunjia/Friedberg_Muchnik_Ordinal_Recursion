module

public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephIndex

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet AlephOmega

universe u

variable {β γ ι μ δ : Ordinal.{u}}

def cardinals : Set Ordinal.{u} := {ρ | ω ≤ ρ ∧ LCardinal ρ}

theorem unbounded : ¬ BddAbove cardinals.{u} := by
  rw [not_bddAbove_iff]
  intro b
  obtain ⟨ρ, l, c⟩ := above (max ω b)
  exact ⟨ρ, ⟨(le_max_left _ _).trans l.le, c⟩, (le_max_right _ _).trans_lt l⟩

noncomputable def alephL : Ordinal.{u} → Ordinal.{u} := enumOrd cardinals

theorem alephL_mono : StrictMono alephL.{u} := enumOrd_strictMono unbounded

theorem alephL_mem (i : Ordinal.{u}) : ω ≤ alephL i ∧ LCardinal (alephL i) :=
  enumOrd_mem unbounded i

theorem isAlephL (i : Ordinal.{u}) : IsAlephL i (alephL i) := by
  refine ⟨(alephL_mem i).1, (alephL_mem i).2, fun j => alephL j.val,
    fun _ _ h => alephL_mono h, ?_⟩
  intro ρ
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨(alephL_mem j).1, alephL_mono j.property, (alephL_mem j).2⟩
  · rintro ⟨w, l, c⟩
    obtain ⟨j, rfl⟩ := enumOrd_surjective unbounded (show ρ ∈ cardinals from ⟨w, c⟩)
    exact ⟨⟨j, alephL_mono.lt_iff_lt.mp l⟩, rfl⟩

theorem alephL_normal : IsNormal alephL.{u} := by
  apply isNormal_enumOrd _ unbounded
  intro s sub ne bd
  obtain ⟨ρ, hr⟩ := ne
  refine ⟨(sub hr).1.trans (le_csSup bd hr), ?_⟩
  intro β h lt
  refine ⟨lt, ?_⟩
  intro δ d t
  obtain ⟨μ, m, dm⟩ := exists_lt_of_lt_csSup ⟨ρ, hr⟩ d
  exact ((sub m).2 β h ((le_csSup bd m).trans_lt lt)).2 _ dm
    (InternalTarget.restrict h t (le_csSup bd m))

theorem alephL_cofinal (l : IsSuccLimit ι) (lt : μ < alephL ι) :
    ∃ i < ι, μ < alephL i := by
  by_contra! bad
  exact lt.not_ge ((isNormal_iff.mp alephL_normal).2 ι l μ bad)

theorem alephL_zero : alephL.{u} 0 = ω :=
  le_antisymm (enumOrd_le_of_forall_lt (show (ω : Ordinal.{u}) ∈ cardinals from
    ⟨le_rfl, omega_card⟩) fun _ lt => (lt.not_ge zero_le).elim) (alephL_mem 0).1

noncomputable def omegaOne : Ordinal.{u} := alephL 1
noncomputable def alpha : Ordinal.{u} := alephL omegaOne

/-- The Friedman ordinal, with both cardinals computed in L. -/
noncomputable def height : Ordinal.{u} := alpha * ω

theorem omega_lt_one : ω < omegaOne.{u} :=
  alephL_zero ▸ (alephL_mono (zero_lt_one : (0 : Ordinal.{u}) < 1))

theorem omegaOne_limit : IsSuccLimit omegaOne.{u} :=
  (alephL_mem 1).2.limit omega_lt_one.le

theorem one_lt_alpha : omegaOne < alpha.{u} :=
  alephL_mono (one_lt_omega0.trans omega_lt_one)

theorem omega_lt_alpha : ω < alpha.{u} := omega_lt_one.trans one_lt_alpha

theorem alpha_card : LCardinal alpha.{u} := (alephL_mem omegaOne).2

theorem alpha_limit : IsSuccLimit alpha.{u} := alpha_card.limit omega_lt_alpha.le

theorem proper : alpha < height.{u} := AlephHeight.Blocks.proper omega_lt_alpha.le

theorem limit : IsSuccLimit height.{u} := AlephHeight.Blocks.limit omega_lt_alpha.le

theorem projectum_eq : projectum height.{u} = alpha :=
  alpha_card.projectum_eq omega_lt_alpha.le

theorem sigmaOneCof_eq : sigmaOneCof height.{u} = ω :=
  AlephHeight.Blocks.sigmaOneCof_eq omega_lt_alpha.le

theorem alephL_lt : alephL ι < alpha ↔ ι < omegaOne :=
  alephL_mono.lt_iff_lt

theorem cofinal (lt : μ < alpha) : ∃ i < omegaOne, μ < alephL i :=
  alephL_cofinal omegaOne_limit lt

theorem small (lt : μ < alpha) {X : ZFSet.{u}} (mem : X ∈ S γ) (sub : X ⊆ S μ) :
    X ∈ S alpha := by
  obtain ⟨i, hi, b⟩ := cofinal lt
  exact alpha_card.reflect ((alephL_mem i).2.limit (alephL_mem i).1)
    (alephL_lt.mpr hi) mem (fun _ hm => S_mono b.le (sub hm))

theorem small_graph {f : Ordinal.{u} → Ordinal.{u}} {G : Obj γ} (lt : μ < alpha)
    (dom : δ ≤ μ) (maps : ∀ i < δ, f i < μ)
    (g : ∀ z, z ∈ G.val ↔ ∃ i < δ, z = ZFSet.pair i.toZFSet (f i).toZFSet) :
    G.val ∈ S alpha := by
  obtain ⟨j, hj, b⟩ := cofinal lt
  have l := (alephL_mem j).2.limit (alephL_mem j).1
  apply alpha_card.reflect l (alephL_lt.mpr hj) G.property
  intro z hz
  obtain ⟨i, hi, rfl⟩ := (g z).mp hz
  exact pair_mem_S ((toZFSet_mem_S l).mpr ((hi.trans_le dom).trans b))
    ((toZFSet_mem_S l).mpr ((maps _ hi).trans b))

theorem lcard_iff (h : IsSuccLimit β) (le : alpha ≤ β) (lt : μ < alpha) :
    LCardinal μ ↔ MCardinal β μ := by
  have hb := lt.trans_le le
  refine ⟨fun r => r _ h hb, ?_⟩
  intro c _ _ b
  refine ⟨b, ?_⟩
  rintro δ d ⟨f, m, i⟩
  obtain ⟨G, g⟩ := m.graph
  have mem := small_graph lt le_rfl (fun j hj => (m.maps j hj).trans d) (G := G) (f := f) g
  exact c.2 δ d ⟨f, ⟨hb, d.trans hb, m.maps, ⟨G.val, S_mono le mem⟩, g⟩, i⟩

theorem greatest_countable (h : IsSuccLimit β) (le : alpha ≤ β)
    (lt : μ < omegaOne) (w : ω ≤ μ) (card : MCardinal β μ) : μ ≤ ω := by
  obtain ⟨i, rfl⟩ := enumOrd_surjective unbounded (show μ ∈ cardinals from
    ⟨w, (lcard_iff h le (lt.trans one_lt_alpha)).mpr card⟩)
  have e := alephL_mono.lt_iff_lt.mp (show alephL i < alephL 1 from lt)
  have q : i = 0 := by simpa using e
  rw [q]
  exact alephL_zero.le

end
end OrdinalRecursion.Splitting.Friedman
