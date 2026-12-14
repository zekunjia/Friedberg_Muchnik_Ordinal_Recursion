module

public import Friedberg_Muchnik_Ordinal_Recursion.PairCarrier
public import Friedberg_Muchnik_Ordinal_Recursion.NativeTrace

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β ρ γ δ i j : Ordinal.{u}}

def NoLast (x : Obj β) : Prop :=
  (∃ y, Mem y x ∧ y = y) ∧ ∀ i, Mem i x → ∃ j, Mem j x ∧ Mem i j

theorem noLast_point (h : IsSuccLimit β) (hd : δ < β) :
    NoLast (point h hd) ↔ IsSuccLimit δ := by
  constructor
  · rintro ⟨⟨y, hy, _⟩, g⟩
    obtain ⟨k, hk, _⟩ := (cut_iff h hd.le y).mp hy
    apply Ordinal.isSuccLimit_iff.mpr
    refine ⟨(zero_le.trans_lt hk).ne', isSuccPrelimit_iff_succ_lt.mpr ?_⟩
    intro i hi
    obtain ⟨y, hy, he⟩ := g (point h (hi.trans hd)) ((point_mem h _ _).mpr hi)
    obtain ⟨j, hj, rfl⟩ := (cut_iff h hd.le y).mp hy
    exact (succ_le_iff.mpr ((point_mem h _ _).mp he)).trans_lt hj
  · intro hl
    refine ⟨⟨point h h.pos, (point_mem h _ _).mpr hl.pos, rfl⟩, ?_⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := (cut_iff h hd.le x).mp hx
    exact ⟨point h ((hl.succ_lt hi).trans hd), (point_mem h _ _).mpr (hl.succ_lt hi),
      (point_mem h _ _).mpr (lt_succ i)⟩

theorem Bounded.noLast {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x : Γ → Obj β}
    (hx : Term v x) : Bounded Mem v (fun w => NoLast (x w)) :=
  (hx.simple.bex (.eq .last .last)).conj
    (.ball hx (hx.lift.simple.bex (.mem (Term.last (v := v)).lift .last)))

def CardinalAt (x : Obj β) : Prop :=
  ∃ ρ < projectum β, ω ≤ ρ ∧ MCardinal β ρ ∧ ρ.toZFSet = x.val

theorem CofBelow.bounded_cardinal (h : IsSuccLimit β) (l : CofBelow β)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x : Γ → Obj β} (hx : Term v x) :
    Bounded Mem v (fun w => CardinalAt (x w)) := by
  have hp := l.proper h
  let T : Obj β := ⟨S (projectum β), by
    rw [← C_eq_S (projectum_limit h)]
    exact (C_mem_S h).mpr hp⟩
  have fail := hx.simple.bex ((Term.param T).simple.bex
    (Bounded.injectionTable hx.lift.lift (Term.last (v := v)).lift .last))
  apply ((Bounded.cut h hp.le hx).conj ((Bounded.noLast hx).conj fail.neg)).congr
  intro w
  change (Cut (projectum β) (x w) ∧ NoLast (x w) ∧
    ¬∃ y, Mem y (x w) ∧ ∃ G, Mem G T ∧ InjectionTable (x w) y G) ↔ _
  constructor
  · rintro ⟨cx, nl, no⟩
    obtain ⟨ρ, hr, eq⟩ := (cut_iff h hp.le _).mp cx
    rw [eq, noLast_point] at nl
    refine ⟨ρ, hr, omega0_le_of_isSuccLimit nl, ⟨hr.trans hp, ?_⟩,
      congrArg Subtype.val eq.symm⟩
    rintro δ hd ⟨f, hf, inj⟩
    obtain ⟨G, graph⟩ := hf.graph
    have small : G.val ∈ S (projectum β) := by
      apply l.relation_carrier h (uniformization h) hr G.property
      intro z hz
      obtain ⟨i, hi, rfl⟩ := (graph z).mp hz
      exact pair_mem_prod.mpr ⟨toZFSet_mem_toZFSet_iff.mpr hi,
        toZFSet_mem_toZFSet_iff.mpr ((hf.maps i hi).trans hd)⟩
    apply no
    rw [eq]
    exact ⟨point h hf.cod, (point_mem h _ _).mpr hd, G, small, .of_graph h hf inj graph⟩
  · rintro ⟨ρ, hr, hw, mc, ex⟩
    have eq : x w = point h mc.1 := Subtype.ext ex.symm
    rw [eq]
    refine ⟨(cut_point h _).mpr hr, (noLast_point h _).mpr (mc.isSuccLimit h hw), ?_⟩
    rintro ⟨y, hy, G, _, table⟩
    obtain ⟨δ, hd, rfl⟩ := (cut_iff h mc.1.le y).mp hy
    exact mc.2 _ hd (table.target h mc.1 (hd.trans mc.1))

noncomputable def nextM (β i : Ordinal.{u}) : Ordinal.{u} :=
  sInf {ρ | i < ρ ∧ ρ < projectum β ∧ ω ≤ ρ ∧ MCardinal β ρ}

theorem CofBelow.nextM_spec (h : IsSuccLimit β) (l : CofBelow β)
    (hi : i < projectum β) :
    i < nextM β i ∧ nextM β i < projectum β ∧ ω ≤ nextM β i ∧ MCardinal β (nextM β i) := by
  obtain ⟨ρ, hr, lt, hw, mc⟩ := l.unbounded_cardinals h hi
  exact csInf_mem (s := {ρ | i < ρ ∧ ρ < projectum β ∧ ω ≤ ρ ∧ MCardinal β ρ})
    ⟨ρ, lt, hr, hw, mc⟩

theorem nextM_le (lt : i < ρ) (hr : ρ < projectum β) (hw : ω ≤ ρ) (mc : MCardinal β ρ) :
    nextM β i ≤ ρ :=
  csInf_le (s := {ρ | i < ρ ∧ ρ < projectum β ∧ ω ≤ ρ ∧ MCardinal β ρ})
    ⟨0, fun _ _ => zero_le⟩ ⟨lt, hr, hw, mc⟩

theorem CofBelow.nextM_mono (h : IsSuccLimit β) (l : CofBelow β)
    (le : i ≤ j) (hj : j < projectum β) : nextM β i ≤ nextM β j := by
  obtain ⟨lt, hr, hw, mc⟩ := l.nextM_spec h hj
  exact nextM_le (le.trans_lt lt) hr hw mc

theorem CofBelow.nextM_graph (h : IsSuccLimit β) (l : CofBelow β)
    (hg : γ < projectum β) (x y : Obj β) :
    let A := point h (hg.trans_le (projectum_le h))
    (Cut (projectum β) x ∧ CardinalAt y ∧ Mem x y ∧ Mem A y ∧
      ∀ z, Mem z y → ¬(CardinalAt z ∧ Mem x z ∧ Mem A z)) ↔
      Graph (projectum β) (fun i => nextM β (max i γ)) x y := by
  dsimp only
  constructor
  · rintro ⟨cx, ⟨ρ, hr, hw, mc, ey⟩, hx, ha, least⟩
    obtain ⟨i, hi, rfl⟩ := (cut_iff h (projectum_le h) _).mp cx
    have eq : y = point h mc.1 := Subtype.ext ey.symm
    subst y
    have le := nextM_le (max_lt ((point_mem h _ _).mp hx) ((point_mem h _ _).mp ha)) hr hw mc
    have e : nextM β (max i γ) = ρ := by
      apply le.eq_or_lt.resolve_right
      intro lt
      obtain ⟨b, hp, hω, c⟩ := l.nextM_spec h (max_lt hi hg)
      obtain ⟨a, d⟩ := max_lt_iff.mp b
      exact least (point h c.1) ((point_mem h _ _).mpr lt) ⟨⟨_, hp, hω, c, rfl⟩,
        (point_mem h _ _).mpr a, (point_mem h _ _).mpr d⟩
    exact ⟨i, hi, rfl, congrArg Ordinal.toZFSet e⟩
  · rintro ⟨i, hi, ex, ey⟩
    obtain ⟨b, hp, hw, mc⟩ := l.nextM_spec h (max_lt hi hg)
    obtain ⟨a, d⟩ := max_lt_iff.mp b
    have e₁ : x = point h (hi.trans_le (projectum_le h)) := Subtype.ext ex.symm
    have e₂ : y = point h mc.1 := Subtype.ext ey.symm
    subst x y
    refine ⟨(cut_point h _).mpr hi, ⟨_, hp, hw, mc, rfl⟩,
      (point_mem h _ _).mpr a, (point_mem h _ _).mpr d, ?_⟩
    rintro z hz ⟨⟨ρ, hr, hω, hc, ez⟩, hx, ha⟩
    have eq : z = point h hc.1 := Subtype.ext ez.symm
    subst z
    exact ((point_mem h _ _).mp hz).not_ge
      (nextM_le (max_lt ((point_mem h _ _).mp hx) ((point_mem h _ _).mp ha)) hr hω hc)

theorem CofBelow.nextM_after_internal (h : IsSuccLimit β) (l : CofBelow β)
    (hg : γ < projectum β) :
    InternalMap β (projectum β) (projectum β) (fun i => nextM β (max i γ)) := by
  have hp := l.proper h
  apply InternalMap.of_bounded h hp hp (fun _ hi => (l.nextM_spec h (max_lt hi hg)).2.1)
  intro Γ v x y hx hy
  let A := point h (hg.trans_le (projectum_le h))
  have test := Bounded.ball hy ((l.bounded_cardinal h .last).conj
    ((Bounded.mem hx.lift .last).conj (.mem (.param A) .last))).neg
  exact ((Bounded.cut h hp.le hx).conj ((l.bounded_cardinal h hy).conj
    ((Bounded.mem hx hy).conj ((Bounded.mem (.param A) hy).conj test)))).congr
    (fun w => l.nextM_graph h hg (x w) (y w))

theorem CofBelow.nextM_internal (h : IsSuccLimit β) (l : CofBelow β) :
    InternalMap β (projectum β) (projectum β) (nextM β) := by
  have e : (fun i => nextM β (max i 0)) = nextM β :=
    funext fun _ => congrArg (nextM β) (max_eq_left zero_le)
  rw [← e]
  exact l.nextM_after_internal h (projectum_limit h).pos

noncomputable def K (β i : Ordinal.{u}) : Ordinal.{u} := nextM β (max i (c β))

noncomputable def Kplus (β i : Ordinal.{u}) : Ordinal.{u} := nextM β (K β i)

theorem CofBelow.K_internal (h : IsSuccLimit β) (l : CofBelow β) :
    InternalMap β (projectum β) (projectum β) (K β) :=
  l.nextM_after_internal h l.1

theorem CofBelow.Kplus_internal (h : IsSuccLimit β) (l : CofBelow β) :
    InternalMap β (projectum β) (projectum β) (Kplus β) :=
  (l.nextM_internal h).comp h (l.K_internal h)

theorem CofBelow.K_mono (h : IsSuccLimit β) (l : CofBelow β) (le : i ≤ j) (hj : j < projectum β) :
    K β i ≤ K β j :=
  l.nextM_mono h (max_le_max le le_rfl) (max_lt hj l.1)

theorem CofBelow.Kplus_mono (h : IsSuccLimit β) (l : CofBelow β) (le : i ≤ j) (hj : j < projectum β) :
    Kplus β i ≤ Kplus β j :=
  l.nextM_mono h (l.K_mono h le hj) ((l.K_internal h).maps j hj)

theorem CofBelow.K_spec (h : IsSuccLimit β) (l : CofBelow β) (hi : i < projectum β) :
    max (max i (c β)) ω < K β i ∧ K β i < projectum β ∧
      ω ≤ K β i ∧ MCardinal β (K β i) := by
  have hw := (omega0_le_of_isSuccLimit (c_limit h)).trans (le_max_right i _)
  rw [max_eq_left hw]
  exact l.nextM_spec h (max_lt hi l.1)

theorem CofBelow.Kplus_spec (h : IsSuccLimit β) (l : CofBelow β) (hi : i < projectum β) :
    K β i < Kplus β i ∧ Kplus β i < projectum β ∧
      ω ≤ Kplus β i ∧ MCardinal β (Kplus β i) :=
  l.nextM_spec h ((l.K_internal h).maps _ hi)

theorem CofBelow.Kplus_regular (h : IsSuccLimit β) (l : CofBelow β) (hi : i < projectum β) :
    NativeRegular β (Kplus β i) := by
  obtain ⟨_, _, hw, mc⟩ := l.K_spec h hi
  obtain ⟨lt, hp, _, mc'⟩ := l.Kplus_spec h hi
  apply l.regular_successor h hp mc' lt hw mc
  intro κ hk hω hc
  exact le_of_not_gt fun t => hk.not_ge (nextM_le t (hk.trans hp) hω hc)

theorem CofBelow.Kplus_le (h : IsSuccLimit β) (l : CofBelow β) (hi : i < projectum β)
    (lt : K β i < ρ) (mc : MCardinal β ρ) : Kplus β i ≤ ρ := by
  rcases lt_or_ge ρ (projectum β) with t | g
  · exact nextM_le lt t ((l.K_spec h hi).2.2.1.trans lt.le) mc
  · exact ((l.Kplus_internal h).maps _ hi).le.trans g

end

end OrdinalRecursion
