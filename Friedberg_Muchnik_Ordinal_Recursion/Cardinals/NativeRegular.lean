module

public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.NativeTarget
public import Friedberg_Muchnik_Ordinal_Recursion.Pairing.Bijection

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order ZFSet Pairing

universe u
variable {β δ γ ρ μ a : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}

def OrdinalTrace (β : Ordinal.{u}) : Prop :=
  ∀ ⦃μ⦄, μ < projectum β → ∀ ⦃P : Obj β → Prop⦄, Native1 Mem P →
    Internal (fun x => Cut μ x ∧ P x)

theorem OrdinalTrace.bounded_binary (h : IsSuccLimit β) (tr : OrdinalTrace β)
    (hd : δ < projectum β) (hg : γ < projectum β) {P : Obj β → Obj β → Prop}
    (n : Native2 Mem P) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y : Γ → Obj β}
    (hx : Term v x) (hy : Term v y) :
    Bounded Mem v (fun w => Cut δ (x w) ∧ Cut γ (y w) ∧ P (x w) (y w)) := by
  let R := fun k => ∃ x y, Decode k x y ∧ P x y
  have nr : Native1 Mem R := by
    have t := @Term.coord (Obj β) 1 0
    have a := Term.last (v := coords (α := Obj β) 1)
    exact (((native_decode h).apply t.lift.lift a.lift .last).conj
      (n.apply a.lift .last)).ex.ex
  have hb := code_lt_projectum h hd hg
  have hb' := hb.trans_le (projectum_le h)
  have hd' := hd.trans_le (projectum_le h)
  have hg' := hg.trans_le (projectum_le h)
  obtain ⟨H, he⟩ := tr hb nr
  have row := (Term.param (v := v) (point h hb')).simple.bex
    ((Bounded.mem .last (.param H)).conj (bounded_reads h hb' .last hx.lift hy.lift))
  apply ((Bounded.cut h hd'.le hx).conj ((Bounded.cut h hg'.le hy).conj row)).congr
  intro w
  constructor
  · rintro ⟨cx, cy, k, _, hk, i, _, ek, ex, ey⟩
    obtain ⟨_, s, t, ⟨j, _, ej, es, et⟩, p⟩ := (he k).mpr hk
    have ij := toZFSet_injective (ek.trans ej.symm)
    subst j
    have e₁ : x w = s := Subtype.ext (ex.symm.trans es)
    have e₂ : y w = t := Subtype.ext (ey.symm.trans et)
    exact ⟨cx, cy, by rwa [e₁, e₂]⟩
  · rintro ⟨cx, cy, p⟩
    obtain ⟨a, ha, ex⟩ := mem_toZFSet_iff.mp cx
    obtain ⟨b, hb, ey⟩ := mem_toZFSet_iff.mp cy
    have hc := code_lt_rectangle ha hb
    let k := point h (hc.trans hb')
    have e₁ : (unpair (code a b)).1.toZFSet = (x w).val := by rwa [unpair_code]
    have e₂ : (unpair (code a b)).2.toZFSet = (y w).val := by rwa [unpair_code]
    exact ⟨cx, cy, k, (point_mem h _ _).mpr hc, (he k).mp ⟨(cut_point h _).mpr hc,
      x w, y w, ⟨_, hc.trans hb', rfl, e₁, e₂⟩, p⟩, _, hc, rfl, e₁, e₂⟩

theorem NativeMap.internal_of_trace (h : IsSuccLimit β) (tr : OrdinalTrace β)
    (hd : δ < projectum β) (hg : γ < projectum β) (hf : NativeMap β δ γ f) :
    InternalMap β δ γ f := by
  apply InternalMap.of_bounded h (hd.trans_le (projectum_le h))
    (hg.trans_le (projectum_le h)) hf.maps
  intro Γ v x y hx hy
  apply (tr.bounded_binary h hd hg hf.native hx hy).congr
  intro w
  refine ⟨fun t => t.2.2, fun e => ⟨?_, ?_, e⟩⟩
  · obtain ⟨i, hi, ex, _⟩ := e
    exact mem_toZFSet_iff.mpr ⟨i, hi, ex⟩
  · obtain ⟨i, hi, _, ey⟩ := e
    exact mem_toZFSet_iff.mpr ⟨_, hf.maps i hi, ey⟩

theorem NativeTarget.internal_of_trace (h : IsSuccLimit β) (tr : OrdinalTrace β)
    (hd : δ < projectum β) (hg : γ < projectum β) (ht : NativeTarget β δ γ) :
    InternalTarget β δ γ := by
  obtain ⟨f, hf, fi⟩ := ht
  exact ⟨f, hf.internal_of_trace h tr hd hg, fi⟩

theorem small_below (h : IsSuccLimit β) (hr : ρ ≤ β) (hm : μ < ρ) (hw : ω ≤ μ)
    (greatest : ∀ κ < ρ, ω ≤ κ → MCardinal β κ → κ ≤ μ) :
    ∀ v < ρ, InternalTarget β v μ := by
  intro v hv
  have hv' := hv.trans_le hr
  apply (internalCardinality_spec h hv').enlarge _ (hm.trans_le hr)
  by_contra! t
  exact t.not_ge (greatest _ ((internalCardinality_le h hv').trans_lt hv)
    (hw.trans t.le) (internalCardinality_mCardinal h hv'))

theorem CofBelow.cardinal_above (h : IsSuccLimit β) (l : CofBelow β) (u : Uniformization β)
    (ha : a < projectum β) :
    ∃ μ < projectum β, a < μ ∧ ω ≤ μ ∧ MCardinal β μ := by
  by_contra bad
  have hb := max_lt ha (l.omega_lt h)
  have hb' := hb.trans_le (projectum_le h)
  let μ := internalCardinality β (max a ω)
  have hm : μ < projectum β := (internalCardinality_le h hb').trans_lt hb
  have hw : ω ≤ μ := omega_le_internalCardinality h hb' (le_max_right _ _)
  have hc := internalCardinality_mCardinal h hb'
  have greatest : ∀ κ < projectum β, ω ≤ κ → MCardinal β κ → κ ≤ μ := by
    intro κ hk hω hκ
    apply hκ.le_internalCardinality h _ hb'
    exact (le_of_not_gt fun t => bad ⟨κ, hk, t, hω, hκ⟩).trans (le_max_left _ _)
  obtain ⟨_, f, hf, cof⟩ := recCof_spec h (projectum_le h)
  have t := NativeTarget.of_cofinal h u (projectum_limit h) (hm.trans_le (projectum_le h))
    (squareClosed_cardinal h hc hw) (small_below h (projectum_le h) hm hw greatest) l.2 hf cof
  exact hm.not_ge (t.projectum_bound h)

def NativeRegular (β ρ : Ordinal.{u}) : Prop :=
  ∀ δ < ρ, ∀ f, NativeMap β δ ρ f → ∃ j < ρ, ∀ i < δ, f i < j

theorem NativeRegular.of_le_recCof (hle : ρ ≤ recCof β ρ) : NativeRegular β ρ := by
  intro δ hd f hf
  by_contra bad
  apply hd.not_ge
  refine hle.trans (recCof_min ⟨hd.le, f, hf, ?_⟩)
  intro j hj
  by_contra none
  exact bad ⟨j, hj, fun i hi => lt_of_not_ge fun ge => none ⟨i, hi, ge⟩⟩

theorem NativeRegular.omega (h : IsSuccLimit β) : NativeRegular β ω :=
  .of_le_recCof (omega0_le_of_isSuccLimit
    (recCof_limit h (omega0_le_of_isSuccLimit h) isSuccLimit_omega0))

theorem NativeRegular.successor (h : IsSuccLimit β) (u : Uniformization β)
    (tr : OrdinalTrace β) (hr : ρ < projectum β) (hc : MCardinal β ρ)
    (hm : μ < ρ) (hw : ω ≤ μ) (mc : MCardinal β μ)
    (greatest : ∀ κ < ρ, ω ≤ κ → MCardinal β κ → κ ≤ μ) :
    NativeRegular β ρ := by
  apply NativeRegular.of_le_recCof
  by_contra! hd
  obtain ⟨_, f, hf, cof⟩ := recCof_spec h hc.1.le
  have t := NativeTarget.of_cofinal h u (hc.isSuccLimit h (hw.trans hm.le)) mc.1
    (squareClosed_cardinal h mc hw) (small_below h hc.1.le hm hw greatest) hd hf cof
  exact hc.2 _ hm (t.internal_of_trace h tr hr (hm.trans hr))

end

end OrdinalRecursion
