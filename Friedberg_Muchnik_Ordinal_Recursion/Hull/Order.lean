module

public import Friedberg_Muchnik_Ordinal_Recursion.StrictHull.Generation

namespace OrdinalRecursion.Hull

@[expose] public section

open Order Ordinal ZFSet OrderCode

universe u

variable {β ν ξ : Ordinal.{u}} {H : Set (Obj β)}

theorem auxiliary_history (h : IsSuccLimit β) (hd : Hull H) (d : RudExpr 1) (x : H)
    (hx : x.val.val = ν.toZFSet) :
    ∃ t : H, t.val.val = Auxiliary.history d ν := by
  have hν := (toZFSet_mem_S h).mp (hx ▸ x.val.property)
  let e : RudExpr 2 := .ifEq (.var 0) (Auxiliary.replayCode d) (.sing (.var 0))
  let a : Fin 1 → Obj β := fun _ => x.val
  have he (t : Obj β) :
      (e.evalObj (Fin.cons t a)).val ≠ ∅ ↔ t.val = Auxiliary.history d ν := by
    let b : Fin 2 → Obj β := Fin.cons t a
    have hb : (fun i => (b i).val) = ![t.val, x.val.val] := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
    change e.eval (fun i => (b i).val) ≠ ∅ ↔ _
    rw [hb, hx]
    unfold e
    rw [RudExpr.eval_ifEq_ne, and_iff_left (RudExpr.eval_sing_ne _ _)]
    exact Auxiliary.replay_iff d
  let t : Obj β := ⟨_, Auxiliary.history_mem_S d h hν⟩
  obtain ⟨u, hu, he'⟩ := hd.witness e a (fun _ => x.property) ⟨t, (he t).mpr rfl⟩
  exact ⟨⟨u, hu⟩, (he u).mp he'⟩

theorem collapse_auxiliary (h : IsSuccLimit β) (hd : Hull H) (d : RudExpr 1) (x : H)
    (hx : x.val.val = ν.toZFSet) (hξ : collapse x = ξ.toZFSet) :
    ∃ y : H, y.val.val = Auxiliary.value d ν ∧ collapse y = Auxiliary.value d ξ := by
  obtain ⟨t, ht⟩ := hd.auxiliary_history h d x hx
  obtain ⟨s, hs, he⟩ := hd.collapse_binary (Auxiliary.replayCode d) t x
  change s.val.val = Auxiliary.replay d t.val.val x.val.val at hs
  rw [hx] at hs
  have hst : s = t := Subtype.ext (Subtype.ext
    (hs.trans ((Auxiliary.replay_iff d (h := t.val.val) (τ := ν)).mpr ht).symm))
  have he' : collapse t = Auxiliary.replay d (collapse t) (collapse x) := hst ▸ he
  rw [hξ, Auxiliary.replay_iff] at he'
  obtain ⟨y, hy, hc⟩ := hd.collapse_binary (Auxiliary.rowCode d) t x
  change y.val.val = Auxiliary.row d t.val.val x.val.val at hy
  change collapse y = Auxiliary.row d (collapse t) (collapse x) at hc
  rw [ht, hx, Auxiliary.row_history _ le_rfl] at hy
  rw [he', hξ, Auxiliary.row_history _ le_rfl] at hc
  exact ⟨y, hy, hc⟩

theorem comparison_back (h : IsSuccLimit β) (hd : Hull H) (x y : H)
    (t : ZFSet.pair (collapse x) (collapse y) ∈ graph (height H)) :
    ZFSet.pair x.val.val y.val.val ∈ graph β := by
  obtain ⟨i, hi, hy⟩ := exists_order_segment hd.height_limit (hd.projection h y)
  have small := (graph_initial hi.le).previous hy t
  obtain ⟨u, eu⟩ := mem_range.mp (ordinal_mem_collapsed.mpr hi)
  have ho : (collapse u).IsOrdinal := by rw [eu]; exact isOrdinal_toZFSet _
  have ord := hd.collapse_ordinal_iff.mp ho
  have eq := ord.toZFSet_rank_eq.symm
  have hu := (toZFSet_mem_S h).mp (eq ▸ u.val.property)
  obtain ⟨T, eqT, colT⟩ := hd.collapse_auxiliary h advance u eq eu
  have hp := congrArg Subtype.val (StrictHull.image_pair h hd x y)
  let p : H := ⟨Eval.pair x.val y.val, hd.basis.pair_mem x.property y.property⟩
  change collapse p = ZFSet.pair (collapse x) (collapse y) at hp
  have r : collapse p ∈ collapse T := by rw [hp, colT]; exact small
  have q : ZFSet.pair x.val.val y.val.val ∈ T.val.val := hd.collapse_mem_iff.mp r
  rw [eqT] at q
  exact graph_mono hu.le q

theorem comparison_iff (h : IsSuccLimit β) (hd : Hull H) (x y : H) :
    ZFSet.pair (collapse x) (collapse y) ∈ graph (height H) ↔
      ZFSet.pair x.val.val y.val.val ∈ graph β := by
  refine ⟨hd.comparison_back h x y, fun t => ?_⟩
  have mem (u : H) : collapse u ∈ carrier (graph (height H)) :=
    (mem_domain_iff hd.height_limit).mpr ((hd.condensation h) ▸ collapse_mem_range u)
  rcases (graph_ordered _).total (mem x) (mem y) with q | q
  · exact q
  · have eq : x = y := Subtype.ext (Subtype.ext
      ((graph_ordered _).antisymm t (hd.comparison_back h y x q)))
    subst y
    exact q

end

end OrdinalRecursion.Hull
