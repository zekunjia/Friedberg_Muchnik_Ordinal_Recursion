module

public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Basis
public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.History

namespace OrdinalRecursion.Hull

@[expose] public section

universe u

open Order Ordinal ZFSet

variable {β ν : Ordinal.{u}} {H : Set (Obj β)} {x : H}

noncomputable def collapsed (H : Set (Obj β)) : ZFSet.{u} :=
  ZFSet.range (fun x : H => collapse x)

theorem collapse_mem_range (x : H) : collapse x ∈ collapsed H := mem_range_self x

theorem collapsed_transitive (H : Set (Obj β)) : (collapsed H).IsTransitive := by
  intro x hx y hy
  obtain ⟨x, rfl⟩ := mem_range.mp hx
  obtain ⟨z, _, rfl⟩ := mem_collapse.mp hy
  exact collapse_mem_range z

theorem collapsed_closed (h : Hull H) : RudClosed (collapsed H) := by
  intro n e v hv
  choose a ha using fun i => mem_range.mp (hv i)
  let b := fun i => (a i).val
  have hb : ∀ i, b i ∈ H := fun i => (a i).property
  refine mem_range.mpr ⟨⟨_, h.basis.eval e hb⟩, ?_⟩
  rw [h.collapse_eval e hb]
  exact congrArg e.eval (funext ha)

theorem collapse_rank_le (x : H) : (collapse x).rank ≤ x.val.val.rank := by
  refine rank_le_iff.mpr ?_
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_collapse.mp hz
  exact (collapse_rank_le y).trans_lt (rank_lt_of_mem hy)
termination_by x.val.val.rank
decreasing_by exact rank_lt_of_mem hy

theorem collapse_empty_iff (h : Hull H) :
    collapse x = ∅ ↔ x.val.val = ∅ := by
  constructor
  · intro he
    by_contra hn
    obtain ⟨y, hy, hm⟩ := h.pick_member x.property hn
    exact notMem_empty _ (he ▸ collapse_mem (x := ⟨y, hy⟩) (y := x) hm)
  · intro he
    apply (eq_empty _).mpr
    intro z hz
    obtain ⟨y, hy, _⟩ := mem_collapse.mp hz
    exact notMem_empty y.val.val (he ▸ hy)

theorem collapse_ordinal_iff (h : Hull H) :
    (collapse x).IsOrdinal ↔ x.val.val.IsOrdinal := by
  let a : Fin 1 → Obj β := fun _ => x.val
  have ha : ∀ i, a i ∈ H := fun _ => x.property
  let e : RudExpr 1 := .ordinalViolations (.var 0)
  have he := h.collapse_empty_iff (x := ⟨_, h.basis.eval e ha⟩)
  rw [h.collapse_eval e ha] at he
  change e.eval (fun _ => collapse x) = ∅ ↔ e.eval (fun _ => x.val.val) = ∅ at he
  simp only [e, eq_empty, RudExpr.no_ordinalViolations_iff] at he
  exact he

noncomputable def height (H : Set (Obj β)) : Ordinal.{u} :=
  ((collapsed H).sep IsOrdinal).rank

theorem ordinals_collapsed (H : Set (Obj β)) :
    (collapsed H).sep IsOrdinal = (height H).toZFSet := by
  have ho : ((collapsed H).sep IsOrdinal).IsOrdinal := by
    apply isOrdinal_iff_forall_mem_isOrdinal.mpr
    refine ⟨?_, fun _ hy => (mem_sep.mp hy).2⟩
    intro y hy z hz
    obtain ⟨hy, ho⟩ := mem_sep.mp hy
    exact mem_sep.mpr ⟨(collapsed_transitive H).mem_trans hz hy, ho.mem hz⟩
  exact ho.toZFSet_rank_eq.symm

theorem ordinal_mem_collapsed :
    ν.toZFSet ∈ collapsed H ↔ ν < height H := by
  rw [← toZFSet_mem_toZFSet_iff, ← ordinals_collapsed, mem_sep]
  exact (and_iff_left (isOrdinal_toZFSet _)).symm

theorem height_limit (h : Hull H) : IsSuccLimit (height H) := by
  have hc := h.collapsed_closed
  have hz : (∅ : ZFSet) ∈ collapsed H := by
    obtain ⟨x, hx⟩ := h.nonempty
    have hm := collapse_mem_range (H := H) ⟨x, hx⟩
    have he : collapse (H := H) ⟨x, hx⟩ \ collapse (H := H) ⟨x, hx⟩ = ∅ := by
      ext
      simp
    exact he ▸ hc.diff hm hm
  rw [Ordinal.isSuccLimit_iff, isSuccPrelimit_iff_succ_lt]
  refine ⟨ne_of_gt (ordinal_mem_collapsed.mp (by rwa [toZFSet_zero])), ?_⟩
  intro ξ hξ
  have hm := ordinal_mem_collapsed.mpr hξ
  apply ordinal_mem_collapsed.mp
  rw [succ_eq_add_one, toZFSet_add_one]
  exact hc.insert hm hm

theorem height_le (H : Set (Obj β)) (hβ : IsSuccLimit β) : height H ≤ β := by
  apply (rank_mono sep_subset).trans
  apply rank_le_iff.mpr
  intro y hy
  obtain ⟨x, rfl⟩ := mem_range.mp hy
  exact (collapse_rank_le x).trans_lt ((rank_lt_of_mem x.val.property).trans_eq (rank_S hβ))

theorem collapse_binary (h : Hull H) (e : RudExpr 2) (x y : H) :
    ∃ z : H, z.val.val = e.eval ![x.val.val, y.val.val] ∧
      collapse z = e.eval ![collapse x, collapse y] := by
  let a : Fin 2 → H := ![x, y]
  have ha (i) : (a i).val ∈ H := (a i).property
  refine ⟨⟨_, h.basis.eval e ha⟩, ?_, ?_⟩
  · change e.eval (fun i => (a i).val.val) = _
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
  · rw [h.collapse_eval e ha]
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl

theorem history_in (h : Hull H) (hβ : IsSuccLimit β) (x : H)
    (hx : x.val.val = ν.toZFSet) :
    ∃ t : H, t.val.val = stageHistory ν := by
  have hν := (toZFSet_mem_S hβ).mp (hx ▸ x.val.property)
  let e : RudExpr 2 := .ifEq (.var 0) StageCheck.replayCode.{u} (.sing (.var 0))
  let a : Fin 1 → Obj β := fun _ => x.val
  have he (t : Obj β) :
      (e.evalObj (Fin.cons t a)).val ≠ ∅ ↔ t.val = stageHistory ν := by
    let b : Fin 2 → Obj β := Fin.cons t a
    have hb : (fun i => (b i).val) = ![t.val, x.val.val] := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
    change e.eval (fun i => (b i).val) ≠ ∅ ↔ _
    rw [hb, hx]
    unfold e
    rw [RudExpr.eval_ifEq_ne, and_iff_left (RudExpr.eval_sing_ne _ _)]
    exact StageCheck.replay_iff
  let t : Obj β := ⟨_, stageHistory_mem_S hβ hν⟩
  obtain ⟨u, hu, he'⟩ := h.witness e a (fun _ => x.property) ⟨t, (he t).mpr rfl⟩
  exact ⟨⟨u, hu⟩, (he u).mp he'⟩

theorem collapse_stages (h : Hull H) (hβ : IsSuccLimit β) (x : H)
    (hx : x.val.val = ν.toZFSet) {ξ : Ordinal.{u}} (hξ : collapse x = ξ.toZFSet) :
    (∃ t : H, t.val.val = stageHistory ν ∧ collapse t = stageHistory ξ) ∧
    (∃ y : H, y.val.val = C ν ∧ collapse y = C ξ) := by
  obtain ⟨t, ht⟩ := h.history_in hβ x hx
  obtain ⟨s, hs, he⟩ := h.collapse_binary StageCheck.replayCode.{u} t x
  change s.val.val = StageCheck.replay t.val.val x.val.val at hs
  rw [hx] at hs
  have hst : s = t := Subtype.ext (Subtype.ext
    (hs.trans ((StageCheck.replay_iff (h := t.val.val) (τ := ν)).mpr ht).symm))
  have he' : collapse t = StageCheck.replay (collapse t) (collapse x) := hst ▸ he
  rw [hξ, StageCheck.replay_iff] at he'
  refine ⟨⟨t, ht, he'⟩, ?_⟩
  obtain ⟨y, hy, hc⟩ := h.collapse_binary StageCheck.rowCode.{u} t x
  change y.val.val = StageCheck.row t.val.val x.val.val at hy
  change collapse y = StageCheck.row (collapse t) (collapse x) at hc
  rw [ht, hx, StageCheck.row_stageHistory le_rfl] at hy
  rw [he', hξ, StageCheck.row_stageHistory le_rfl] at hc
  exact ⟨y, hy, hc⟩

private noncomputable def keysCode : RudExpr 2 :=
  .bUnion (.ordinals (.var 0)) (.bUnion (.var 1)
    (.ifEq (.var 0) (.comp StageCheck.replayCode.{u} ![.var 0, .var 1])
      (.ifMem (.var 3) (.comp StageCheck.rowCode.{u} ![.var 0, .var 1]) (.sing (.var 1)))))

private theorem mem_keys {T a z : ZFSet.{u}} :
    z ∈ keysCode.{u}.eval ![T, a] ↔ ∃ i ∈ T.sep IsOrdinal, ∃ h ∈ T,
      h = StageCheck.replay h i ∧ a ∈ StageCheck.row h i ∧ z = i := by
  simp only [keysCode, RudExpr.mem_eval_bUnion, RudExpr.eval_ordinals,
    RudExpr.mem_ifEq, RudExpr.mem_ifMem, RudExpr.eval_sing, mem_singleton, Auxiliary.binary_comp]
  rfl

theorem covering_index (h : Hull H) (hβ : IsSuccLimit β) (x : H) :
    ∃ i : H, ∃ ν < β, i.val.val = ν.toZFSet ∧ x.val.val ∈ C ν := by
  have hx : x.val.val ∈ ⋃ j : Set.Iio β, C j := by
    rw [← S_eq_iUnion_C hβ]
    exact x.val.property
  rw [mem_iUnion] at hx
  obtain ⟨ν, hx⟩ := hx
  let a : Fin 1 → Obj β := fun _ => x.val
  have he (t : Obj β) : (keysCode.{u}.evalObj (Fin.cons t a)).val =
      keysCode.{u}.eval ![t.val, x.val.val] := by
    let b : Fin 2 → Obj β := Fin.cons t a
    refine congrArg keysCode.{u}.eval (show (fun i => (b i).val) = ![t.val, x.val.val] from ?_)
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
  let z := ν.val.toZFSet
  let u := stageHistory ν.val
  let t : Obj β := ⟨{z, u}, (S_rudClosed _).upair
    ((toZFSet_mem_S hβ).mpr ν.property) (stageHistory_mem_S hβ ν.property)⟩
  have ht : z ∈ (keysCode.{u}.evalObj (Fin.cons t a)).val := by
    rw [he, mem_keys]
    refine ⟨z, mem_sep.mpr ⟨mem_pair.mpr (.inl rfl), isOrdinal_toZFSet _⟩,
      u, mem_pair.mpr (.inr rfl), StageCheck.replay_iff.mpr rfl, ?_, rfl⟩
    unfold u z
    rwa [StageCheck.row_stageHistory le_rfl]
  obtain ⟨w, hw, hn⟩ := h.witness keysCode.{u} a (fun _ => x.property)
    ⟨t, fun he => notMem_empty z (he ▸ ht)⟩
  have hm := h.basis.eval keysCode.{u} (a := Fin.cons w a) (by
    intro i
    cases i using Fin.cases with
    | zero => exact hw
    | succ => exact x.property)
  obtain ⟨i, hi, hm'⟩ := h.pick_member hm hn
  unfold Mem at hm'
  rw [he, mem_keys] at hm'
  obtain ⟨j, hj, s, _, hs, hxs, rfl⟩ := hm'
  have ho := (mem_sep.mp hj).2
  have hξ := ho.toZFSet_rank_eq
  refine ⟨⟨i, hi⟩, i.val.rank, (rank_lt_of_mem i.property).trans_eq (rank_S hβ),
    hξ.symm, ?_⟩
  rw [← hξ] at hs hxs
  rwa [StageCheck.replay_iff.mp hs, StageCheck.row_stageHistory le_rfl] at hxs

theorem collapsed_subset (h : Hull H) (hβ : IsSuccLimit β) : collapsed H ⊆ S (height H) := by
  intro z hz
  obtain ⟨x, rfl⟩ := mem_range.mp hz
  obtain ⟨i, ν, _, hi, hx⟩ := h.covering_index hβ x
  have ho := (h.collapse_ordinal_iff (x := i)).mpr (by rw [hi]; exact isOrdinal_toZFSet _)
  have he := ho.toZFSet_rank_eq.symm
  obtain ⟨t, ht, hc⟩ := (h.collapse_stages hβ i hi he).2
  have hν := (ordinal_mem_collapsed (H := H) (ν := (collapse i).rank)).mp
    (he ▸ collapse_mem_range i)
  have hm : Mem x.val t.val := by
    change x.val.val ∈ t.val.val
    rwa [ht]
  have hm' := collapse_mem (x := x) (y := t) hm
  rw [hc] at hm'
  exact (S_transitive _).mem_trans hm' ((C_mem_S h.height_limit).mpr hν)

theorem condensation (h : Hull H) (hβ : IsSuccLimit β) : collapsed H = S (height H) := by
  apply le_antisymm (h.collapsed_subset hβ)
  intro z hz
  rw [S_eq_iUnion_C h.height_limit, mem_iUnion] at hz
  obtain ⟨ξ, hz⟩ := hz
  obtain ⟨i, he⟩ := mem_range.mp ((ordinal_mem_collapsed (H := H)).mpr ξ.property)
  have ho := (h.collapse_ordinal_iff (x := i)).mp (by rw [he]; exact isOrdinal_toZFSet _)
  obtain ⟨t, _, ht⟩ := (h.collapse_stages hβ i ho.toZFSet_rank_eq.symm he).2
  exact (collapsed_transitive _).mem_trans hz (ht ▸ collapse_mem_range t)

theorem collapse_mem_S (h : Hull H) (hβ : IsSuccLimit β) (x : H) : collapse x ∈ S β :=
  S_mono (height_le H hβ) (h.collapsed_subset hβ (collapse_mem_range x))

end

end OrdinalRecursion.Hull
