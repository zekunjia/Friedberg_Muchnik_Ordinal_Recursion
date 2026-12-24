module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PredictionRun

namespace OrdinalRecursion.Splitting.Prediction

@[expose] public section

open Order Ordinal ZFSet Hull Pairing Outer.Record Marked

universe u

variable {β σ μ b : Ordinal.{u}} {H : Set (Obj β)} {h : IsSuccLimit β}
  {l : ScopeData β} {a : SuccessorData β σ μ} {F x z : Obj β}

theorem Table.represented (p : Table h l F) (hd : Hull H)
    (hf : F ∈ H) (hx : x ∈ H) (cx : Cut (theta β) x) (r : RowAt F x z) :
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

theorem cut_theta (t : BoundedHull h a H b) (hx : Cut b x) : Cut (theta β) x :=
  toZFSet_subset_toZFSet_iff.mpr a.bound ((t.cut x).mp hx).1

theorem Table.fixed_row (p : Table h l F) (t : BoundedHull h a H b)
    (hf : F ∈ H) (hx : Cut b x) (r : RowAt F x z) : z ∈ Fixed H := by
  have cx := cut_theta t hx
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

theorem Table.image_rows (t : BoundedHull h a H b) (G : H) (p : Table h l G.val)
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
    let w : H := ⟨y, p.represented t.hull G.property m (cut_theta t hx) r⟩
    have u := (row w).mp r
    rw [fixed w r] at u
    exact u

theorem Table.restrict_first (t : BoundedHull h a H b)
    (G i j X D : H) (p : Table h l G.val)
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

theorem Table.no_miss (p : Table h l F) (a : SuccessorData β σ μ) :
    ¬ Any h (point h a.card.1) F := by
  intro miss
  obtain ⟨i, j, X, D, f⟩ := first_exists h miss
  obtain ⟨H, b, t, _, c⟩ := strict_hull_bound h a (a.limit h).pos ![F, i, j, X, D]
  have q := Table.restrict_first t ⟨F, c 0⟩ ⟨i, c 1⟩ ⟨j, c 2⟩ ⟨X, c 3⟩ ⟨D, c 4⟩ p f
  let u := point h (t.lt.trans a.card.1)
  have hu : Mem u D := by
    apply f.1.2.2.2.1.2.2 _ ((point_mem h _ _).mpr t.lt)
    refine ⟨⟨point h h.pos, (point_mem h _ _).mpr t.limit.pos⟩, fun r hr => ?_⟩
    obtain ⟨z, hz, hz'⟩ := q.1.2.2.2.1.2.1 r hr
    exact ⟨z, (mem_meet.mp hz).1, (mem_meet.mp hz).2, hz'⟩
  exact f.1.2.2.2.2 u hu (p.hit
    ((cut_point h _).mpr (t.lt.trans_le a.bound)) q)

theorem Table.club_hit (p : Table h l F) (a : SuccessorData β σ μ)
    {i j X D : Obj β} (hi : Mem i (Eval.tag h 2)) (hj : Cut σ j)
    (s : ∀ x, Mem x X → Cut σ x) (c : ClubIn (point h a.card.1) D) :
    ∃ x, Mem x D ∧ RowAt F x (Eval.triple i j (meet X x)) := by
  by_contra e
  exact p.no_miss a ⟨i, j, X, D, hi, hj, s, c, fun x m r => e ⟨x, m, r⟩⟩

variable {δ ρ : Ordinal.{u}} {P : Obj β → Prop}

theorem club_for (h : IsSuccLimit β) (a : SuccessorData β σ μ) (d : δ < σ) :
    ∃ D : Obj β, ClubIn (point h a.card.1) D ∧
      ∀ {b} (hb : b < σ), Mem (point h (hb.trans a.card.1)) D →
        δ < b ∧ IsSuccLimit b ∧ ClosedPairs b := by
  let Q' : Obj β := ⟨unpairGraph σ, unpairGraph_mem_S h a.card.1⟩
  let e := point h (d.trans a.card.1)
  let p := fun x => Mem e x ∧ Outer.Record.NoLast x ∧ PairClosed Q' x
  have x := @Term.coord (Obj β) 1 0
  have t := (Bounded.mem (.param e) x).conj ((no_last_bounded x).conj (pairClosed_bounded Q' x))
  obtain ⟨D, m⟩ := t.separate (p := p) (point h a.card.1)
  have eq {b} (hb : b < σ) : Mem (point h (hb.trans a.card.1)) D ↔
      δ < b ∧ IsSuccLimit b ∧ ClosedPairs b := by
    rw [m, and_iff_right ((point_mem h _ _).mpr hb)]
    unfold p e Q'
    rw [point_mem, pairClosed_iff h a.card.1 hb]
    exact and_congr_right fun lt =>
      and_congr (no_last_iff h (hb.trans a.card.1) (zero_le.trans_lt lt)) .rfl
  refine ⟨D, ⟨fun z hz => ((m z).mp hz).1, ?_, ?_⟩, fun hb => (eq hb).mp⟩
  · intro u hu
    obtain ⟨i, hi, rfl⟩ := (cut_iff h a.card.1.le u).mp hu
    obtain ⟨H, b, r, lt, _⟩ := strict_hull_bound h a (max_lt hi d) (n := 0)
      (fun j => Fin.elim0 j)
    exact ⟨_, (eq r.lt).mpr ⟨(le_max_right _ _).trans_lt lt, r.limit, r.closed⟩,
      (point_mem h _ _).mpr ((le_max_left _ _).trans_lt lt)⟩
  · rintro u hu ⟨⟨w, hw⟩, cof⟩
    obtain ⟨b, hb, rfl⟩ := (cut_iff h a.card.1.le u).mp hu
    obtain ⟨z, hz, hz', _⟩ := cof w hw
    obtain ⟨k, hk, rfl⟩ := (cut_iff h (hb.trans a.card.1).le z).mp hz'
    have lt := ((eq (hk.trans hb)).mp hz).1.trans hk
    refine (eq hb).mpr ⟨lt, (no_last_iff h (hb.trans a.card.1) (zero_le.trans_lt lt)).mp ?_, ?_⟩
    · intro v hv
      obtain ⟨u, _, m, q⟩ := cof v hv
      exact ⟨u, m, q⟩
    · intro i j hi hj
      have bd := max_lt hi hj
      obtain ⟨u, md, mb, mu⟩ := cof (point h (bd.trans (hb.trans a.card.1)))
        ((point_mem h _ _).mpr bd)
      obtain ⟨r, hr, rfl⟩ := (cut_iff h (hb.trans a.card.1).le u).mp mb
      have lt := (point_mem h _ _).mp mu
      exact (((eq (hr.trans hb)).mp md).2.2 i j ((le_max_left _ _).trans_lt lt)
        ((le_max_right _ _).trans_lt lt)).trans hr

theorem Table.unbounded (p : Table h l F) (a : SuccessorData β σ μ)
    {i j X : Obj β} (hi : Mem i (Eval.tag h 2)) (hj : Cut σ j)
    (s : ∀ x, Mem x X → Cut σ x) (d : δ < σ) :
    ∃ b, ∃ hb : b < σ, δ < b ∧ IsSuccLimit b ∧ ClosedPairs b ∧
      RowAt F (point h (hb.trans a.card.1))
        (Eval.triple i j (meet X (point h (hb.trans a.card.1)))) := by
  obtain ⟨D, c, spec⟩ := club_for h a d
  obtain ⟨u, m, r⟩ := p.club_hit a hi hj s c
  obtain ⟨b, hb, rfl⟩ := (cut_iff h a.card.1.le u).mp (c.1 u m)
  obtain ⟨lt, lim, cl⟩ := spec hb m
  exact ⟨b, hb, lt, lim, cl, r⟩

theorem Table.hit_at (p : Table h l F) (a : SuccessorData β σ μ)
    {i j : Obj β} (hi : Mem i (Eval.tag h 2)) (hj : Cut σ j) (d : δ < σ)
    (q : Internal (fun x => Cut σ x ∧ P x)) : Hit h F σ δ i j P := by
  obtain ⟨X, g⟩ := q
  obtain ⟨b, hb, lt, lim, cl, r⟩ := p.unbounded a hi hj (X := X) (fun x m => ((g x).mpr m).1) d
  refine ⟨b, hb, lt, lim, cl, hb.trans a.card.1, _, r, fun x => ?_⟩
  rw [mem_meet, ← g]
  exact ⟨fun t => ⟨t.2, t.1.2⟩,
    fun t => ⟨⟨toZFSet_subset_toZFSet_iff.mpr hb.le t.1, t.2⟩, t.1⟩⟩

theorem Table.hit_limit (p : Table h l F) (u : LimitOfCardinals β ρ)
    (w : ω < ρ) (t : ρ ≤ theta β) {i j : Obj β}
    (hi : Mem i (Eval.tag h 2)) (hj : Cut ρ j) (d : δ < ρ)
    (q : ∀ σ < ρ, Internal (fun x => Cut σ x ∧ P x)) : Hit h F ρ δ i j P := by
  obtain ⟨ν, v, e⟩ := mem_toZFSet_iff.mp hj
  obtain ⟨σ, s, m, μ, a⟩ := u.successor t w (max_lt d v)
  have j' : Cut σ j := mem_toZFSet_iff.mpr ⟨ν, (le_max_right _ _).trans_lt m, e⟩
  obtain ⟨b, hb, r⟩ := p.hit_at a hi j' ((le_max_left _ _).trans_lt m) (q σ s)
  exact ⟨b, hb.trans s, r⟩

theorem Table.hit_strict (p : Table h l F) (c : MCardinal β ρ)
    (w : ω < ρ) (t : ρ ≤ theta β) (u : ρ < theta β ∨ LimitOfCardinals β ρ)
    {i j : Obj β} (hi : Mem i (Eval.tag h 2)) (hj : Cut ρ j) (d : δ < ρ)
    (q : StrictPredicate Mem P) : Hit h F ρ δ i j P := by
  have lim (v : LimitOfCardinals β ρ) : Hit h F ρ δ i j P :=
    p.hit_limit v w t hi hj d (fun _ lt => PartialBound.threshold_backward h (lt.trans_le t) q)
  rcases u with lt | v
  · rcases successor_or_limit h c w t with ⟨μ, a⟩ | v
    · exact p.hit_at a hi hj d (PartialBound.threshold_backward h lt q)
    · exact lim v
  · exact lim v

theorem Table.value (p : Table h l F) {x z : Obj β}
    (cx : Cut (theta β) x) (r : RowAt F x z) :
    z = (ops h).empty ∨ ∃ i j X, z = Eval.triple i j X ∧ Mem i (Eval.tag h 2) ∧ Mem j x ∧
      (∀ u, Mem u X → Mem u x) ∧ Outer.Record.NoLast x := by
  rcases ((p.row cx).mp r).2.2 with ⟨i, j, X, D, f, eq⟩ | ⟨_, eq⟩
  · obtain ⟨mi, mj, s, c, _⟩ := f.1
    refine .inr ⟨i, j, X, eq, mi, mj, s, fun u m => ?_⟩
    obtain ⟨v, n, t⟩ := c.2.1 u m
    exact ⟨v, c.1 _ n, t⟩
  · exact .inl eq

end
end OrdinalRecursion.Splitting.Prediction
