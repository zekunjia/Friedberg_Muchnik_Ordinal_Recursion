module

public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Value
public import Friedberg_Muchnik_Ordinal_Recursion.Marked.FirstTransfer
public import Friedberg_Muchnik_Ordinal_Recursion.Marked.Run
public import Friedberg_Muchnik_Ordinal_Recursion.Outer.Delay

namespace OrdinalRecursion.Marked

@[expose] public section

open Order Ordinal ZFSet Hull

universe u

variable {β σ μ b : Ordinal.{u}} {H : Set (Obj β)} {h : IsSuccLimit β}
  {l : CofBelow β} {a : SuccessorData β σ μ} {F x z : Obj β}

theorem Prediction.represented (p : Prediction h l F) (hd : Hull H)
    (hf : F ∈ H) (hx : x ∈ H) (cx : Cut (projectum β) x) (r : RowAt F x z) :
    z ∈ H := by
  let e : RudExpr 3 := TestCode.row (.var 1) (.var 2) (.var 0)
  let v := ![F, x]
  have t (w : Obj β) : TestCode.Pass e (Fin.cons w v) ↔ RowAt F x w := by
    unfold e
    rw [TestCode.pass_row]
    rfl
  have hv (i : Fin 2) : v i ∈ H :=
    Fin.cases hf (fun j => Fin.cases hx (fun k => Fin.elim0 k) j) i
  obtain ⟨w, hw, q⟩ := hd.witness e v hv ⟨z, (t z).mpr r⟩
  exact (p.total cx).unique ((t w).mp q) r ▸ hw

theorem image_row (h : IsSuccLimit β) (hd : Hull H) (G x y : H) :
    RowAt G.val x.val y.val ↔ RowAt (hd.imageObj h G) (hd.imageObj h x) (hd.imageObj h y) := by
  have t := TestCode.collapse_iff h hd
    (TestCode.row (.var 0) (.var 1) (.var 2) : RudExpr 3) ![G, x, y]
  rw [TestCode.pass_row, TestCode.pass_row] at t
  exact t

theorem mark_lt (t : BoundedHull h a H b) : Cut b (Eval.tag h 2) :=
  toZFSet_mem_toZFSet_iff.mpr ((natCast_lt_omega0 2).trans_le (omega0_le_of_isSuccLimit t.limit))

theorem cut_projectum (t : BoundedHull h a H b) (hx : Cut b x) : Cut (projectum β) x :=
  toZFSet_subset_toZFSet_iff.mpr (a.bound.trans (theta_le h (names h))) ((t.cut x).mp hx).1

theorem Prediction.fixed_row (p : Prediction h l F) (t : BoundedHull h a H b)
    (hf : F ∈ H) (hx : Cut b x) (r : RowAt F x z) : z ∈ Fixed H := by
  have cx := cut_projectum t hx
  have hz := p.represented t.hull hf ((t.cut x).mp hx).2 cx r
  rcases ((p.row cx).mp r).2.2 with ⟨i, j, Y, D, q, rfl⟩ | ⟨_, rfl⟩
  · have inside (w : Obj β) (m : Mem w x) : w ∈ Fixed H :=
      t.fixed w ((isOrdinal_toZFSet b).isTransitive.mem_trans m hx)
    have hi := t.fixed i ((isOrdinal_toZFSet b).isTransitive.mem_trans q.1.1 (mark_lt t))
    have hy := (t.hull.basis.unpair (t.hull.basis.unpair
      (x := i) (y := Eval.pair j Y) hz).2).2
    have fy : Y ∈ Fixed H := ⟨hy, fixed_subset hy (fun w m => inside w (q.1.2.2.1 w m))⟩
    exact t.hull.fixed_basis.pair_mem hi (t.hull.fixed_basis.pair_mem (inside j q.1.2.1) fy)
  · exact ⟨hz, (t.hull.collapse_empty_iff (x := ⟨_, hz⟩)).mpr rfl⟩

theorem Prediction.image_rows (t : BoundedHull h a H b) (G : H) (p : Prediction h l G.val)
    (x : Obj β) (hx : Cut b x) (y : Obj β) :
    RowAt (t.hull.imageObj h G) x y ↔ RowAt G.val x y := by
  obtain ⟨m, e⟩ := t.fixed x hx
  have ex : t.hull.imageObj h ⟨x, m⟩ = x := Subtype.ext e
  have row (w : H) : RowAt G.val x w.val ↔
      RowAt (t.hull.imageObj h G) x (t.hull.imageObj h w) := by
    have u := image_row h t.hull G ⟨x, m⟩ w
    rw [ex] at u
    exact u
  have fixed (w : H) (r : RowAt G.val x w.val) : t.hull.imageObj h w = w.val :=
    Subtype.ext (p.fixed_row t G.property hx r).choose_spec
  constructor
  · intro r
    have inside : collapse G ∈ S (height H) := (t.hull.condensation h) ▸ collapse_mem_range G
    unfold RowAt Mem at r
    rw [Eval.pair_val] at r
    have m := (pair_fields (S_transitive _) ((S_transitive _).mem_trans r inside)).2
    obtain ⟨w, rfl⟩ := lift_field h t.hull y m
    have u := (row w).mpr r
    rw [fixed w u]
    exact u
  · intro r
    let w : H := ⟨y, p.represented t.hull G.property m (cut_projectum t hx) r⟩
    have u := (row w).mp r
    rw [fixed w r] at u
    exact u

theorem restrict_subset (t : BoundedHull h a H b) (X : H)
    (s : ∀ u, Mem u X.val → Cut σ u) :
    t.hull.imageObj h X = meet X.val (point h (t.lt.trans a.card.1)) := by
  apply obj_ext
  intro z
  rw [mem_meet]
  change z.val ∈ collapse X ↔ Mem z X.val ∧ Cut b z
  rw [mem_collapse]
  constructor
  · rintro ⟨w, m, e⟩
    have c := (t.cut w.val).mpr ⟨s _ m, w.property⟩
    have eq : w.val = z := Subtype.ext ((t.fixed _ c).choose_spec.symm.trans e)
    exact eq ▸ (show Mem w.val X.val ∧ Cut b w.val from ⟨m, c⟩)
  · rintro ⟨m, c⟩
    obtain ⟨hz, e⟩ := t.fixed z c
    exact ⟨⟨z, hz⟩, m, e⟩

theorem Prediction.restrict_first (t : BoundedHull h a H b)
    (G i j X D : H) (p : Prediction h l G.val)
    (f : First h (point h a.card.1) G.val i.val j.val X.val D.val) :
    let u := point h (t.lt.trans a.card.1)
    First h u G.val i.val j.val (meet X.val u) (meet D.val u) := by
  let I : H := ⟨_, (t.fixed _ (mark_lt t)).choose⟩
  let s : H := ⟨_, t.top⟩
  let u := point h (t.lt.trans a.card.1)
  have eqI : t.hull.imageObj h I = Eval.tag h 2 := Subtype.ext (t.fixed _ (mark_lt t)).choose_spec
  have es : t.hull.imageObj h s = u := Subtype.ext t.image
  have ei : t.hull.imageObj h i = i.val := Subtype.ext
    (t.fixed i.val ((isOrdinal_toZFSet b).isTransitive.mem_trans f.1.1 (mark_lt t))).choose_spec
  have ej : t.hull.imageObj h j = j.val := Subtype.ext
    (t.fixed j.val ((t.cut j.val).mpr ⟨f.1.2.1, j.property⟩)).choose_spec
  have q := f.image t.hull I s G i j X D rfl eqI
  rw [es, ei, ej, restrict_subset t X f.1.2.2.1, restrict_subset t D f.1.2.2.2.1.1] at q
  exact (first_congr (x := u) (p.image_rows t G) _ _ _ _).mp q

theorem Prediction.no_miss (p : Prediction h l F) (a : SuccessorData β σ μ) :
    ¬ Any h (point h a.card.1) F := by
  intro miss
  obtain ⟨i, j, X, D, f⟩ := first_exists h miss
  obtain ⟨H, b, t, _, c⟩ := strict_hull_bound h l a (a.limit h).pos ![F, i, j, X, D]
  have q := Prediction.restrict_first t ⟨F, c 0⟩ ⟨i, c 1⟩ ⟨j, c 2⟩ ⟨X, c 3⟩ ⟨D, c 4⟩ p f
  let u := point h (t.lt.trans a.card.1)
  have hu : Mem u D := by
    apply f.1.2.2.2.1.2.2 _ ((point_mem h _ _).mpr t.lt)
    refine ⟨⟨point h h.pos, (point_mem h _ _).mpr t.limit.pos⟩, fun r hr => ?_⟩
    obtain ⟨z, hz, hz'⟩ := q.1.2.2.2.1.2.1 r hr
    exact ⟨z, (mem_meet.mp hz).1, (mem_meet.mp hz).2, hz'⟩
  exact f.1.2.2.2.2 u hu (p.hit
    ((cut_point h _).mpr (t.lt.trans_le (a.bound.trans (theta_le h (names h))))) q)

theorem Prediction.club_hit (p : Prediction h l F) (a : SuccessorData β σ μ)
    {i j X D : Obj β} (hi : Mem i (Eval.tag h 2)) (hj : Cut σ j)
    (s : ∀ x, Mem x X → Cut σ x) (c : ClubIn (point h a.card.1) D) :
    ∃ x, Mem x D ∧ RowAt F x (Eval.triple i j (meet X x)) := by
  by_contra e
  exact p.no_miss a ⟨i, j, X, D, hi, hj, s, c, fun x m r => e ⟨x, m, r⟩⟩

end
end OrdinalRecursion.Marked
