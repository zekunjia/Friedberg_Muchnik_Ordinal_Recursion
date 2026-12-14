module

public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Absolute
public import Friedberg_Muchnik_Ordinal_Recursion.StrictHull.Bound

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order ZFSet Hull Pairing

universe u

variable {β μ σ b δ : Ordinal.{u}} {H : Set (Obj β)} {n : ℕ}

namespace Hull

theorem reflect_row (hd : Hull H) {R D y : Obj β} (hr : R ∈ H) (hd' : D ∈ H)
    (hy : y ∈ H) (p : ∃ x, Mem x D ∧ RowAt R x y) :
    ∃ x ∈ H, Mem x D ∧ RowAt R x y := by
  let e : RudExpr 4 := TestCode.both (TestCode.belongs (.var 0) (.var 1))
    (TestCode.row (.var 2) (.var 0) (.var 3))
  let a : Fin 3 → Obj β := ![D, R, y]
  have ha (i : Fin 3) : a i ∈ H :=
    Fin.cases hd' (fun j => Fin.cases hr (fun k => Fin.cases hy (fun m => Fin.elim0 m) k) j) i
  have t (x : Obj β) : TestCode.Pass e (Fin.cons x a) ↔ Mem x D ∧ RowAt R x y := by
    unfold e
    rw [TestCode.pass_both, TestCode.pass_belongs, TestCode.pass_row]
    rfl
  obtain ⟨x, hx⟩ := p
  obtain ⟨z, hz, q⟩ := hd.witness e a ha ⟨x, (t x).mpr hx⟩
  exact ⟨z, hz, (t z).mp q⟩

theorem recover_members (hd : Hull H) {D C : Obj β} (d : D ∈ H) (c : C ∈ H)
    (seed : ∀ z, Mem z C → z ∈ H) (t : ∃ T, InjectionTable D C T) :
    ∀ x, Mem x D → x ∈ H := by
  obtain ⟨T, ht, inj⟩ := hd.reflect_injection d c t
  intro x hx
  obtain ⟨y, hy, r⟩ := inj.1 x hx
  obtain ⟨z, hz, e, p⟩ := hd.reflect_row ht d (seed y hy) ⟨x, hx, r⟩
  exact (inj.2 z e x hx y hy y hy p r).mpr rfl ▸ hz

theorem successor_in (h : IsSuccLimit β) (hd : Hull H) (t : δ < β) (x : point h t ∈ H) :
    point h (h.succ_lt t) ∈ H := by
  let e : RudExpr 1 := .join (.sing (.var 0)) (.var 0)
  have eq : point h (h.succ_lt t) = e.evalObj (fun _ => point h t) := by
    apply Subtype.ext
    change (succ δ).toZFSet = e.eval (fun _ => δ.toZFSet)
    rw [succ_eq_add_one, toZFSet_add_one, insert_eq]
    exact ((RudExpr.eval_join _ _ _).trans (by rw [RudExpr.eval_sing]; rfl)).symm
  rw [eq]
  exact hd.basis.eval e (fun _ => x)

theorem downward (h : IsSuccLimit β) (hd : Hull H) (hs : σ < β) (hm : μ < σ)
    (hw : ω ≤ μ) (greatest : ∀ κ < σ, ω ≤ κ → MCardinal β κ → κ ≤ μ)
    (m : point h (hm.trans hs) ∈ H) (seed : ∀ z, Cut μ z → z ∈ H)
    (x : Obj β) (hx : x ∈ H) (cx : Cut σ x) : ∀ y, Mem y x → y ∈ H := by
  obtain ⟨i, hi, rfl⟩ := (cut_iff h hs.le x).mp cx
  exact hd.recover_members hx m seed
    ((small_below h hs.le hm hw greatest i hi).table h (hi.trans hs) (hm.trans hs))

theorem initial_cut (h : IsSuccLimit β) (hd : Hull H) (hs : σ < β)
    (sm : point h hs ∈ H)
    (down : ∀ x : Obj β, x ∈ H → Cut σ x → ∀ y, Mem y x → y ∈ H) :
    ∃ b < height H, collapse (H := H) ⟨point h hs, sm⟩ = b.toZFSet ∧
      ∀ z : Obj β, Cut b z ↔ Cut σ z ∧ z ∈ H := by
  let s : H := ⟨_, sm⟩
  have ord := hd.collapse_ordinal_iff (x := s) |>.mpr (isOrdinal_toZFSet σ)
  let b := (collapse s).rank
  have eq : collapse s = b.toZFSet := ord.toZFSet_rank_eq.symm
  have hb := ordinal_mem_collapsed (H := H) |>.mp (eq ▸ collapse_mem_range s)
  have fix (x : H) (hx : Cut σ x.val) : collapse x = x.val.val := by
    apply fixed_subset
    have t := ((isOrdinal_toZFSet σ).mem hx).isTransitive
    exact fixed_base t (down _ x.property hx)
  refine ⟨b, hb, eq, fun z => ?_⟩
  change z.val ∈ b.toZFSet ↔ _
  rw [← eq, mem_collapse]
  constructor
  · rintro ⟨x, hx, ex⟩
    have he : x.val = z := Subtype.ext ((fix x hx).symm.trans ex)
    exact he ▸ (show Cut σ x.val ∧ x.val ∈ H from ⟨hx, x.property⟩)
  · rintro ⟨cz, hz⟩
    exact ⟨⟨z, hz⟩, cz, fix _ cz⟩

theorem cut_limit (h : IsSuccLimit β) (hd : Hull H) (hs : IsSuccLimit σ) (hs' : σ < β)
    (cut : ∀ z : Obj β, Cut b z ↔ Cut σ z ∧ z ∈ H) (hb : b < β) :
    IsSuccLimit b := by
  have pt (i : Ordinal.{u}) (hi : i < β) :
      i < b ↔ i < σ ∧ point h hi ∈ H := by
    rw [← cut_point h hi, cut, cut_point]
  rw [Ordinal.isSuccLimit_iff, isSuccPrelimit_iff_succ_lt]
  refine ⟨ne_of_gt ((pt 0 h.pos).mpr ⟨hs.pos, ?_⟩), ?_⟩
  · have eq : point h h.pos = (ops h).empty := Subtype.ext toZFSet_zero
    rw [eq]
    exact hd.basis.empty_mem hd.nonempty h
  · intro i hi
    obtain ⟨t, e⟩ := (pt i (hi.trans hb)).mp hi
    exact (pt _ ((hs.succ_lt t).trans hs')).mpr ⟨hs.succ_lt t, hd.successor_in h _ e⟩

theorem cut_pairs (h : IsSuccLimit β) (hd : Hull H) (card : MCardinal β σ)
    (hw : ω ≤ σ) (q : (⟨unpairGraph σ, unpairGraph_mem_S h card.1⟩ : Obj β) ∈ H)
    (cut : ∀ z : Obj β, Cut b z ↔ Cut σ z ∧ z ∈ H) (hb : b < β) :
    ClosedPairs b := by
  intro i j hi hj
  let x := point h (hi.trans hb)
  let y := point h (hj.trans hb)
  obtain ⟨a, hx⟩ := (cut x).mp ((cut_point h _).mpr hi)
  obtain ⟨d, hy⟩ := (cut y).mp ((cut_point h _).mpr hj)
  have t := code_lt_cardinal h card hw ((cut_point h _).mp a) ((cut_point h _).mp d)
  let z := point h (t.trans card.1)
  apply (cut_point h (t.trans card.1)).mp
  refine (cut z).mpr ⟨(cut_point h _).mpr t, hd.recover q (hd.basis.pair_mem hx hy) ?_ ?_⟩
  · unfold RowAt Mem
    rw [Eval.pair_val]
    exact mem_unpairGraph_pair.mpr ⟨t, rfl⟩
  · intro w m
    unfold RowAt Mem at m
    rw [Eval.pair_val] at m
    obtain ⟨k, hk, e, _⟩ := unpairGraph_iff.mp m
    have ew : w = point h (hk.trans card.1) := Subtype.ext e
    subst w
    exact (point_eq h _ _).mpr (mem_unpairGraph_pair.mp m).2.symm

end Hull

structure SuccessorData (β σ μ : Ordinal.{u}) : Prop where
  bound : σ ≤ theta β
  card : MCardinal β σ
  smaller : μ < σ
  infinite : ω ≤ μ
  previous : MCardinal β μ
  greatest : ∀ κ < σ, ω ≤ κ → MCardinal β κ → κ ≤ μ

theorem SuccessorData.limit (h : IsSuccLimit β) (a : SuccessorData β σ μ) :
    IsSuccLimit σ := a.card.isSuccLimit h (a.infinite.trans a.smaller.le)

structure BoundedHull (h : IsSuccLimit β) (a : SuccessorData β σ μ)
    (H : Set (Obj β)) (b : Ordinal.{u}) : Prop where
  hull : Hull H
  outside : OutsideClosed h H
  height_lt : height H < σ
  previous : point h a.previous.1 ∈ H
  seed : ∀ z, Cut μ z → z ∈ H
  top : point h a.card.1 ∈ H
  pairing : (⟨unpairGraph σ, unpairGraph_mem_S h a.card.1⟩ : Obj β) ∈ H
  below : b < height H
  image : collapse (H := H) ⟨point h a.card.1, top⟩ = b.toZFSet
  cut : ∀ z : Obj β, Cut b z ↔ Cut σ z ∧ z ∈ H
  limit : IsSuccLimit b
  closed : ClosedPairs b

theorem BoundedHull.mk_of_cut (h : IsSuccLimit β) (a : SuccessorData β σ μ)
    (hd : Hull H) (s : OutsideClosed h H) (hh : height H < σ)
    (prev : point h a.previous.1 ∈ H) (seed : ∀ z, Cut μ z → z ∈ H)
    (top : point h a.card.1 ∈ H)
    (pairing : (⟨unpairGraph σ, unpairGraph_mem_S h a.card.1⟩ : Obj β) ∈ H) :
    ∃ b, BoundedHull h a H b := by
  obtain ⟨b, hb, eq, cut⟩ := hd.initial_cut h a.card.1 top
    (hd.downward h a.card.1 a.smaller a.infinite a.greatest prev seed)
  have hb' := hb.trans_le (height_le H h)
  exact ⟨b, hd, s, hh, prev, seed, top, pairing, hb, eq, cut,
    hd.cut_limit h (a.limit h) a.card.1 cut hb',
    hd.cut_pairs h a.card (a.infinite.trans a.smaller.le) pairing cut hb'⟩

theorem strict_hull_bound (h : IsSuccLimit β) (l : CofBelow β) (a : SuccessorData β σ μ)
    (hd : δ < σ) (p : Fin n → Obj β) :
    ∃ (H : Set (Obj β)) (b : Ordinal.{u}), BoundedHull h a H b ∧ δ < b ∧ ∀ i, p i ∈ H := by
  let x := point h (hd.trans a.card.1)
  let r : Fin 4 → Obj β :=
    ![point h a.previous.1, point h a.card.1, ⟨unpairGraph σ, unpairGraph_mem_S h a.card.1⟩, x]
  let d := Fin.append r p
  have lim := a.previous.isSuccLimit h a.infinite
  have cl : ClosedPairs μ := fun _ _ => code_lt_cardinal h a.previous a.infinite
  obtain ⟨H, hu, s, hh, seed, const⟩ := StrictHull.small_at h l
    (pairingCodes h lim a.previous.1.le cl) a.bound a.card a.smaller d
  have hr (i : Fin 4) : r i ∈ H := by
    simpa only [d, Fin.append_left] using const (Fin.castAdd n i)
  have hp (i : Fin n) : p i ∈ H := by
    simpa only [d, Fin.append_right] using const (Fin.natAdd 4 i)
  obtain ⟨b, t⟩ := BoundedHull.mk_of_cut h a hu s hh (hr 0) seed (hr 1) (hr 2)
  exact ⟨H, b, t, (cut_point h _).mp ((t.cut x).mpr ⟨(cut_point h _).mpr hd, hr 3⟩), hp⟩

end
end OrdinalRecursion
