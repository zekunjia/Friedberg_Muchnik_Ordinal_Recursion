module

public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.NativeRegular
public import Friedberg_Muchnik_Ordinal_Recursion.Hull.CarrierCollapse
public import Friedberg_Muchnik_Ordinal_Recursion.Hull.CollapsedListing

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order ZFSet Hull Pairing

universe u
variable {β μ ρ δ : Ordinal.{u}} {X : ZFSet.{u}} {H : Set (Obj β)}

namespace Hull

theorem recover (hd : Hull H) {R x y : Obj β} (hr : R ∈ H) (hy : y ∈ H)
    (hx : RowAt R x y) (unique : ∀ z, RowAt R z y → z = x) : x ∈ H := by
  let e : RudExpr 3 := .ifMem (.orderedPair (.var 0) (.var 1)) (.var 2) (.sing (.var 0))
  let a : Fin 2 → Obj β := ![y, R]
  have ha (i : Fin 2) : a i ∈ H :=
    Fin.cases hy (fun j => Fin.cases hr (fun k => Fin.elim0 k) j) i
  have test (z : Obj β) : (e.evalObj (Fin.cons z a)).val ≠ ∅ ↔ RowAt R z y := by
    unfold e RowAt Mem
    rw [RudExpr.evalObj, RudExpr.eval_ifMem_ne, and_iff_left (RudExpr.eval_sing_ne _ _),
      RudExpr.eval_orderedPair, Eval.pair_val]
    rfl
  obtain ⟨z, hz, he⟩ := hd.witness e a ha ⟨x, (test x).mpr hx⟩
  exact (unique z ((test z).mp he)) ▸ hz

theorem recover_ordinals (h : IsSuccLimit β) (hd : Hull H)
    {f : Ordinal.{u} → Ordinal.{u}} (hf : InternalMap β δ μ f)
    (inj : Set.InjOn f (Set.Iio δ)) (l : IsSuccLimit μ)
    (seed : ∀ x : Obj β, x.val ∈ S μ → x ∈ H) {R : Obj β} (hr : R ∈ H)
    (graph : ∀ z, z ∈ R.val ↔ ∃ i < δ, z = ZFSet.pair i.toZFSet (f i).toZFSet) :
    ∀ x : Obj β, x.val ∈ δ.toZFSet → x ∈ H := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := (cut_iff h hf.dom.le x).mp hx
  let y := point h ((hf.maps i hi).trans hf.cod)
  apply hd.recover hr (seed y ((toZFSet_mem_S l).mpr (hf.maps i hi)))
  · unfold RowAt Mem
    rw [Eval.pair_val, graph]
    exact ⟨i, hi, rfl⟩
  · intro z hz
    unfold RowAt Mem at hz
    rw [Eval.pair_val, graph] at hz
    obtain ⟨j, hj, he⟩ := hz
    obtain ⟨ez, ey⟩ := pair_inj.mp he
    have ij := inj hi hj (toZFSet_injective ey)
    subst j
    exact Subtype.ext ez

theorem contains_of_ordinals (h : IsSuccLimit β) (hd : Hull H)
    (l : IsSuccLimit δ) (hb : δ ≤ β) (seed : ∀ x : Obj β, x.val ∈ δ.toZFSet → x ∈ H) :
    ∀ x : Obj β, x.val ∈ S δ → x ∈ H := by
  apply hd.basis.contains_level l
  intro ν hn
  let x := point h (hn.trans_le hb)
  obtain ⟨hx, eq⟩ := fixed_base (isOrdinal_toZFSet δ).isTransitive seed x
    (toZFSet_mem_toZFSet_iff.mpr hn)
  obtain ⟨y, hy, _⟩ := (hd.collapse_stages h ⟨x, hx⟩ (ν := ν) rfl (ξ := ν) eq).2
  exact ⟨y.val, y.property, hy⟩

theorem fixed_subset {x : Obj β} (hx : x ∈ H)
    (fixed : ∀ z : Obj β, Mem z x → z ∈ Fixed H) :
    collapse (H := H) ⟨x, hx⟩ = x.val := by
  ext z
  rw [mem_collapse]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨_, eq⟩ := fixed y.val hy
    rw [eq]
    exact hy
  · intro hz
    obtain ⟨m, eq⟩ := fixed (objOfMem (y := x) hz) hz
    exact ⟨⟨_, m⟩, hz, eq⟩

end Hull

theorem reflect_small_subset (h : IsSuccLimit β) (u : Uniformization β)
    (hr : MCardinal β ρ) (hl : IsSuccLimit δ) (hd : δ < ρ)
    (hp : internalCardinality β δ < projectum β) (hx : X ∈ S β) (sub : X ⊆ S δ) :
    X ∈ S ρ := by
  have hb := hd.trans hr.1
  have mc := internalCardinality_mCardinal h hb
  have hw := omega_le_internalCardinality h hb (omega0_le_of_isSuccLimit hl)
  have l := mc.isSuccLimit h hw
  have cl : ClosedPairs (internalCardinality β δ) := fun _ _ => code_lt_cardinal h mc hw
  obtain ⟨f, hf, inj⟩ := internalCardinality_spec h hb
  obtain ⟨R, graph⟩ := hf.graph
  let x : Obj β := ⟨X, hx⟩
  obtain ⟨H, hull, seed, c, E, n, d, s, all⟩ := small_hull_parameters h u mc.1 l cl ![x, R]
  have ord := hull.recover_ordinals h hf inj l seed (R := R) (c 1) graph
  have base := hull.contains_of_ordinals h hl hb.le ord
  have eq := Hull.fixed_subset (H := H) (x := x) (c 0)
    (fun z hz => fixed_base (S_transitive δ) base z (sub hz))
  have lt := SmallListing.height_lt_cardinal h u hull.height_limit (height_le H h)
    hr ((internalCardinality_le h hb).trans_lt hd) hp n d s all
  have mem := collapse_mem_range (H := H) ⟨x, c 0⟩
  rw [hull.condensation h, eq] at mem
  exact S_mono lt.le mem

theorem reflect_subset_of_le_projectum (h : IsSuccLimit β) (u : Uniformization β)
    (hr : MCardinal β ρ) (hp : ρ ≤ projectum β) (hl : IsSuccLimit δ) (hd : δ < ρ)
    (hx : X ∈ S β) (sub : X ⊆ S δ) : X ∈ S ρ :=
  reflect_small_subset h u hr hl hd
    ((internalCardinality_le h (hd.trans hr.1)).trans_lt (hd.trans_le hp)) hx sub

theorem CofBelow.subset_carrier (h : IsSuccLimit β) (l : CofBelow β) (u : Uniformization β)
    (hd : δ < projectum β) (hx : X ∈ S β) (sub : X ⊆ δ.toZFSet) :
    X ∈ S (projectum β) := by
  obtain ⟨μ, hm, lt, hw, mc⟩ := l.cardinal_above h u hd
  have hl := mc.isSuccLimit h hw
  apply reflect_subset_of_le_projectum h u (projectum_mCardinal h (l.proper_of_uniformization h u))
    le_rfl hl hm hx
  intro z hz
  obtain ⟨i, hi, rfl⟩ := mem_toZFSet_iff.mp (sub hz)
  exact (toZFSet_mem_S hl).mpr (hi.trans lt)

theorem CofBelow.relation_carrier (h : IsSuccLimit β) (l : CofBelow β) (u : Uniformization β)
    (hd : δ < projectum β) (hx : X ∈ S β)
    (sub : X ⊆ ZFSet.prod δ.toZFSet δ.toZFSet) : X ∈ S (projectum β) := by
  obtain ⟨μ, hm, lt, hw, mc⟩ := l.cardinal_above h u hd
  have hl := mc.isSuccLimit h hw
  apply reflect_subset_of_le_projectum h u (projectum_mCardinal h (l.proper_of_uniformization h u))
    le_rfl hl hm hx
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod.mp (sub hz)
  obtain ⟨i, hi, rfl⟩ := mem_toZFSet_iff.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_toZFSet_iff.mp hb
  exact pair_mem_S ((toZFSet_mem_S hl).mpr (hi.trans lt)) ((toZFSet_mem_S hl).mpr (hj.trans lt))

end

end OrdinalRecursion
