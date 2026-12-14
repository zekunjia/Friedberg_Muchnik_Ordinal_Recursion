module

public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Search
public import Friedberg_Muchnik_Ordinal_Recursion.Names.Naming
public import Friedberg_Muchnik_Ordinal_Recursion.Names.StageListing
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.Collection

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet StageListing

universe u
variable {β η μ : Ordinal.{u}} {P E : Obj β → Obj β → Prop}

theorem names_of_pairing (h : IsSuccLimit β) (cl : ClosedPairs (projectum β)) :
    HasNames β :=
  names_of_codes h (pairingCodes h (projectum_limit h) (projectum_le h) cl)

def Selects (h : IsSuccLimit β) (P : Obj β → Obj β → Prop) : Prop :=
  ∀ e, (∃ y, SectionOfCode h e y) → ∃ y, P e y ∧ SectionOfCode h e y

theorem StageListing.EnumeratedHull.search (h : IsSuccLimit β) (r : Selects h P)
    (e : EnumeratedHull η μ P E) : SearchClosed h {z | ∃ k, E k z} := by
  intro z hz s
  obtain ⟨y, py, sy⟩ := r z s
  exact ⟨y, e.select z y hz py, sy⟩

theorem StageListing.EnumeratedHull.all_ordinals (h : IsSuccLimit β)
    (l : IsSuccLimit η) (hc : sigmaOneCof β < η) (r : Selects h P)
    (e : EnumeratedHull η μ P E)
    (down : ∀ z, (∃ k, E k z) → ∀ x, Mem x z → ∃ k, E k x)
    {f : Ordinal.{u} → Ordinal.{u}} (hf : NativeMap β (sigmaOneCof β) β f)
    (cof : ∀ j < β, ∃ i < sigmaOneCof β, j ≤ f i)
    (a : Obj β) (ha : a.val ∈ S η)
    (desc : ∀ t x, SectionOfCode h (Eval.pair a t) x ↔ Graph (sigmaOneCof β) f t x) :
    ∀ j (hj : j < β), ∃ k, E k (point h hj) := by
  intro j hj
  obtain ⟨i, hi, hi'⟩ := cof (succ j) (h.succ_lt hj)
  let t := point h (hi.trans_le hf.dom)
  have ht : ∃ k, E k t := e.contains _ ((toZFSet_mem_S l).2 (hi.trans hc))
  have ha' := e.contains a ha
  have key : ∃ k, E k (Eval.pair a t) := e.basis.pair_mem ha' ht
  have cell := (desc t (point h (hf.maps i hi))).2 ⟨i, hi, rfl, rfl⟩
  obtain ⟨y, hy, sy⟩ := e.search h r _ key ⟨_, cell⟩
  obtain ⟨m, _, aeq, yeq⟩ := (desc t y).1 sy
  have mi : m = i := toZFSet_injective aeq
  subst m
  apply down y hy
  change j.toZFSet ∈ y.val
  rw [← yeq]
  exact toZFSet_mem_toZFSet_iff.2 (succ_le_iff.1 hi')

theorem CofBelow.proper_of_hulls (h : IsSuccLimit β) (lo : CofBelow β)
    (cp : ClosedPairs (projectum β))
    (card : ∀ ν, MCardinal β ν → ω ≤ ν → ClosedPairs ν)
    (unif : Uniformization β)
    (p : Unary P) (r : Selects h P)
    (γ : Ordinal.{u}) (hγ : γ < β)
    (trans : ∀ η μ, IsSuccLimit η → η < β → γ < η → ∀ E, EnumeratedHull η μ P E →
      ∀ z, (∃ k, E k z) → ∀ x, Mem x z → ∃ k, E k x) :
    projectum β < β := by
  refine (projectum_le h).lt_of_ne ?_
  intro eq
  have cw := lo.omega_lt h
  have cc := lo.1
  rw [eq] at cp cw cc
  obtain ⟨_, f, hf, cof⟩ := recCof_spec h (γ := β) le_rfl
  obtain ⟨a, desc⟩ := FixedPoint.insertion h (universalTable_spec h) hf.native
  obtain ⟨ν, hv, aν⟩ := mem_fine h a
  obtain ⟨η, he, l, high⟩ := cp.above cw (max_lt (max_lt hv cc) hγ)
  have high₀ := (le_max_left _ _).trans_lt high
  have highγ := (le_max_right _ _).trans_lt high
  have ha : a.val ∈ S η := by
    rw [← C_eq_S l]
    exact C_mono (le_max_left _ _ |>.trans high₀.le) aν
  let μ := internalCardinality β η
  have mc : MCardinal β μ := internalCardinality_mCardinal h he
  have om : ω ≤ μ := omega_le_internalCardinality h he (omega0_le_of_isSuccLimit l)
  let codes := pairingCodes h (mc.isSuccLimit h om) mc.1.le (card μ mc om)
  obtain ⟨g, ng, inj⟩ := internalCardinality_spec h he
  obtain ⟨E, e⟩ := hull h l codes ng.native inj p
  have all := e.all_ordinals h l ((le_max_right _ _).trans_lt high₀) r
    (trans η μ l he highγ E e) hf cof a ha desc
  have bound := projectum_le_of_listing h unif mc.1.le e.native e.domain e.single all
  exact (not_le_of_gt mc.1) (eq ▸ bound : β ≤ μ)

end OrdinalRecursion
