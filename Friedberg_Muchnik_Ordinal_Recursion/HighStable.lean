module

public import Friedberg_Muchnik_Ordinal_Recursion.HighReflect
public import Friedberg_Muchnik_Ordinal_Recursion.CheckingSupply

@[expose] public section

namespace OrdinalRecursion.Regular

open Ordinal Order ZFSet Hull MatrixTest Pairing

universe u

variable {β μ δ θ τ : Ordinal.{u}} {H : Set (Obj β)} {n : ℕ}

structure Previous (β μ : Ordinal.{u}) : Prop where
  card : MCardinal β (projectum β)
  smaller : μ < projectum β
  infinite : ω ≤ μ
  previous : MCardinal β μ
  greatest : ∀ κ < projectum β, ω ≤ κ → MCardinal β κ → κ ≤ μ

structure Stable (h : IsSuccLimit β) (a : Previous β μ) (H : Set (Obj β)) (δ : Ordinal.{u}) :
    Prop where
  hull : Hull H
  small : height H < projectum β
  previous : point h a.previous.1 ∈ H
  top : point h a.card.1 ∈ H
  below : δ < height H
  image : collapse (H := H) ⟨point h a.card.1, top⟩ = δ.toZFSet
  cut : ∀ z : Obj β, Cut δ z ↔ Cut (projectum β) z ∧ z ∈ H
  limit : IsSuccLimit δ
  closed : ClosedPairs δ

theorem stable_above (h : IsSuccLimit β) (a : Previous β μ) (ht : θ < projectum β)
    (p : Fin n → Obj β) :
    ∃ (H : Set (Obj β)) (δ : Ordinal.{u}), Stable h a H δ ∧ θ < δ ∧ ∀ i, p i ∈ H := by
  let x := point h (ht.trans a.card.1)
  let r : Fin 4 → Obj β :=
    ![point h a.previous.1, point h a.card.1, ⟨Q (projectum β), Q_mem_S h a.card.1⟩, x]
  let d := Fin.append r p
  have lim := a.previous.isSuccLimit h a.infinite
  have cl : ClosedPairs μ := fun _ _ => code_lt_cardinal h a.previous a.infinite
  obtain ⟨H, hd, base, c, E, ne, de, s, all⟩ := small_hull_parameters h (uniformization h)
    a.previous.1 lim cl d
  have lt := SmallListing.height_lt_cardinal h (uniformization h) hd.height_limit
    (height_le H h) a.card a.smaller a.smaller ne de s all
  have seed (z : Obj β) (hz : Cut μ z) : z ∈ H := by
    obtain ⟨i, hi, rfl⟩ := (cut_iff h a.previous.1.le z).mp hz
    exact base _ ((toZFSet_mem_S lim).mpr hi)
  have hr (i : Fin 4) : r i ∈ H := by
    simpa only [d, Fin.append_left] using c (Fin.castAdd n i)
  have hp (i : Fin n) : p i ∈ H := by
    simpa only [d, Fin.append_right] using c (Fin.natAdd 4 i)
  obtain ⟨δ, hb, eq, cut⟩ := hd.initial_cut h a.card.1 (hr 1)
    (hd.downward h a.card.1 a.smaller a.infinite a.greatest (hr 0) seed)
  have hb' := hb.trans_le (height_le H h)
  have l := hd.cut_limit h (projectum_limit h) a.card.1 cut hb'
  have closed := hd.cut_pairs h a.card (a.infinite.trans a.smaller.le) (hr 2) cut hb'
  exact ⟨H, δ, ⟨hd, lt, hr 0, hr 1, hb, eq, cut, l, closed⟩,
    (cut_point h _).mp ((cut x).mpr ⟨(cut_point h _).mpr ht, hr 3⟩), hp⟩

namespace Stable

variable {h : IsSuccLimit β} {a : Previous β μ}

theorem lt (t : Stable h a H δ) : δ < projectum β := t.below.trans t.small

theorem fixed (t : Stable h a H δ) (x : Obj β) (hx : Cut δ x) : x ∈ Fixed H :=
  fixed_base (isOrdinal_toZFSet δ).isTransitive (fun z m => ((t.cut z).mp m).2) x hx

theorem previous_lt (t : Stable h a H δ) : μ < δ :=
  (cut_point h _).mp ((t.cut _).mpr ⟨(cut_point h _).mpr a.smaller, t.previous⟩)

theorem previous_eq (t : Stable h a H δ) :
    t.hull.imageObj h ⟨point h a.previous.1, t.previous⟩ = point h a.previous.1 :=
  Subtype.ext (t.fixed _ ((cut_point h a.previous.1).mpr t.previous_lt)).choose_spec

theorem above (t : Stable h a H δ) {T : Obj β} (m : T.val ∈ S τ)
    (i : InjectionTable (point h (t.lt.trans a.card.1)) (point h a.previous.1) T) :
    height H < τ := by
  apply lt_of_not_ge
  intro le
  have ins := S_mono le m
  rw [← t.hull.condensation h] at ins
  obtain ⟨u, hu⟩ := mem_range.mp ins
  have tr := t.hull.collapse_injection h ⟨point h a.card.1, t.top⟩
    ⟨point h a.previous.1, t.previous⟩ u
  have top : t.hull.imageObj h ⟨point h a.card.1, t.top⟩ = point h (t.lt.trans a.card.1) :=
    Subtype.ext t.image
  have eq : t.hull.imageObj h u = T := Subtype.ext hu
  rw [t.previous_eq, top, eq] at tr
  exact a.card.2 μ a.smaller ((tr.mpr i).target h a.card.1 a.previous.1)

theorem inside (t : Stable h a H δ) (ht : θ < δ) : InternalTarget (height H) θ μ := by
  have ys := ht.trans t.lt
  let x := point h (ys.trans a.card.1)
  obtain ⟨m, eq⟩ := t.fixed x ((cut_point h _).mpr ht)
  have rt := (small_below h a.card.1.le a.smaller a.infinite a.greatest θ ys).table h
    (ys.trans a.card.1) a.previous.1
  obtain ⟨R, hr, inj⟩ := t.hull.reflect_injection m t.previous rt
  have tr := t.hull.collapse_injection h ⟨x, m⟩ ⟨_, t.previous⟩ ⟨R, hr⟩
  have ex : t.hull.imageObj h ⟨x, m⟩ = x := Subtype.ext eq
  rw [ex, t.previous_eq] at tr
  let im := t.hull.imageObj h ⟨R, hr⟩
  have mem : im.val ∈ S (height H) := by
    rw [← t.hull.condensation h]
    exact collapse_mem_range (H := H) ⟨R, hr⟩
  have l := t.hull.height_limit
  have u := ht.trans t.below
  have v := t.previous_lt.trans t.below
  have i : InjectionTable (point l u) (point l v) (⟨im.val, mem⟩ : Obj (height H)) :=
    (Outer.injection_change (D' := point l u) (C' := point l v) (T' := ⟨im.val, mem⟩)
      (D := x) (C := point h a.previous.1) (T := im) rfl rfl rfl).mp (tr.mp inj)
  exact i.target l u v

theorem trace (t : Stable h a H δ) (l : IsSuccLimit τ) (ht : τ < β) (e : height H < τ)
    (q : RudExpr (n + 3)) (c : Fin n → H) :
    ∃ z : Obj β, z.val ∈ S τ ∧
      ∀ x : Obj β, Mem x z ↔ Cut δ x ∧ holds q (fun i => (c i).val) x x := by
  let b : Obj τ := ⟨collapsed H, by
    rw [t.hull.condensation h, ← C_eq_S t.hull.height_limit]
    exact (C_mem_S l).2 e⟩
  let f : H → Obj τ := fun x => ⟨collapse x, (S_transitive τ).mem_trans
    (collapse_mem_range x) b.property⟩
  let p := fun i => f (c i)
  obtain ⟨y, hy⟩ := (restricted_bounded l q p b).separate
    (p := restricted q p b) (point l (t.below.trans e))
  let z : Obj β := ⟨y.val, S_mono ht.le y.property⟩
  have info (x : Obj β) (hx : Cut δ x) :
      Mem x z ↔ holds q (fun i => (c i).val) x x := by
    obtain ⟨m, eq⟩ := t.fixed x hx
    have tr := transfer_obj t.hull q c ⟨x, m⟩ ⟨x, m⟩ f (fun _ => rfl)
    have g := hy (f ⟨x, m⟩)
    have ef : (f ⟨x, m⟩).val = x.val := eq
    have cx : Mem (f ⟨x, m⟩) (point l (t.below.trans e)) := by unfold Mem; rw [ef]; exact hx
    rw [and_iff_right cx] at g
    have edge : Mem x z ↔ Mem (f ⟨x, m⟩) y := by unfold Mem; rw [ef]
    exact edge.trans (g.trans tr.symm)
  refine ⟨z, y.property, fun x => ⟨fun m => ?_, fun w => (info x w.1).mpr w.2⟩⟩
  have cut : Cut δ x := ((hy (objOfMem (y := y) m)).mp m).1
  exact ⟨cut, (info x cut).mp m⟩

end Stable

theorem Previous.inside (h : IsSuccLimit β) (a : Previous β μ) (θ : Ordinal.{u})
    (ht : θ < projectum β) : ∃ γ < projectum β,
      IsSuccLimit γ ∧ θ < γ ∧ μ < γ ∧ InternalTarget γ θ μ := by
  obtain ⟨_, _, t, lt, _⟩ := stable_above h a ht (n := 0) (fun i => Fin.elim0 i)
  exact ⟨_, t.small, t.hull.height_limit, lt.trans t.below, t.previous_lt.trans t.below,
    t.inside lt⟩

theorem Previous.supply (h : IsSuccLimit β) (a : Previous β μ) : Outer.Supply β (projectum β) μ :=
  ⟨a.card, a.previous, a.infinite, a.smaller, le_rfl, a.inside h⟩

end OrdinalRecursion.Regular

end
