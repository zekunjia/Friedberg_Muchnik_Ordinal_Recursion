module

public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Order
public import Friedberg_Muchnik_Ordinal_Recursion.Marked.First

namespace OrdinalRecursion.Marked

@[expose] public section

open Order Ordinal ZFSet Hull OrderCode

universe u

variable {β : Ordinal.{u}} {H : Set (Obj β)} {h : IsSuccLimit β}

theorem pair_fields {T x y : ZFSet.{u}} (t : T.IsTransitive)
    (m : ZFSet.pair x y ∈ T) : x ∈ T ∧ y ∈ T := by
  have p : ({x, y} : ZFSet.{u}) ∈ T := t.mem_trans (mem_pair.mpr (.inr rfl)) m
  exact ⟨t.mem_trans (mem_pair.mpr (.inl rfl)) p, t.mem_trans (mem_pair.mpr (.inr rfl)) p⟩

theorem image_pack (h : IsSuccLimit β) (hd : Hull H) (i a X D : H) :
    ∃ w : H, w.val = Eval.pairTriple i.val a.val X.val D.val ∧ hd.imageObj h w =
      Eval.pairTriple (hd.imageObj h i) (hd.imageObj h a) (hd.imageObj h X) (hd.imageObj h D) := by
  let p : H := ⟨_, hd.basis.pair_mem a.property X.property⟩
  let t : H := ⟨_, hd.basis.pair_mem i.property p.property⟩
  have hp : hd.imageObj h p = Eval.pair (hd.imageObj h a) (hd.imageObj h X) :=
    StrictHull.image_pair h hd a X
  have ht : hd.imageObj h t = Eval.pair (hd.imageObj h i) (hd.imageObj h p) :=
    StrictHull.image_pair h hd i p
  refine ⟨⟨_, hd.basis.pair_mem t.property D.property⟩, rfl, ?_⟩
  rw [StrictHull.image_pair h hd t D, ht, hp]
  rfl

theorem lift_field (h : IsSuccLimit β) (hd : Hull H) (z : Obj β)
    (m : z.val ∈ S (height H)) : ∃ w : H, hd.imageObj h w = z := by
  rw [← hd.condensation h] at m
  obtain ⟨w, e⟩ := mem_range.mp m
  exact ⟨w, Subtype.ext e⟩

theorem before_image (h : IsSuccLimit β) (hd : Hull H) (w : H) (z : Obj β)
    (t : Before z (hd.imageObj h w)) : z.val ∈ S (height H) := by
  have mw : collapse w ∈ OrderCode.carrier (graph (height H)) :=
    (mem_domain_iff hd.height_limit).mpr ((hd.condensation h) ▸ collapse_mem_range w)
  have p := (graph_initial (height_le H h)).previous mw t
  exact (mem_domain_iff hd.height_limit).mp ((graph_ordered _).ends p).1

theorem First.image (hd : Hull H) (I x G i a X D : H) (eI : I.val = Eval.tag h 2)
    (eI' : hd.imageObj h I = Eval.tag h 2) (q : First h x.val G.val i.val a.val X.val D.val) :
    First h (hd.imageObj h x) (hd.imageObj h G) (hd.imageObj h i) (hd.imageObj h a)
      (hd.imageObj h X) (hd.imageObj h D) := by
  have transfer (j b Y E : H) := image_qualifies h hd I x G j b Y E
  simp only [eI, eI'] at transfer
  refine ⟨(transfer i a X D).mp q.1, fun j b Y E e => ?_⟩
  obtain ⟨w, hw, ew⟩ := image_pack h hd i a X D
  rw [← ew]
  rcases (graph_ordered β).total ((mem_domain_iff h).mpr (hd.imageObj h w).property)
      ((mem_domain_iff h).mpr (Eval.pairTriple j b Y E).property) with r | r
  · exact r
  have small := before_image h hd w (Eval.pairTriple j b Y E) r
  have tr := S_transitive (height H)
  obtain ⟨mt, mE⟩ := pair_fields (x := (Eval.triple j b Y).val) (y := E.val) tr small
  obtain ⟨mj, mp⟩ := pair_fields (x := j.val) (y := (Eval.pair b Y).val) tr mt
  obtain ⟨mb, mY⟩ := pair_fields (x := b.val) (y := Y.val) tr mp
  obtain ⟨j, rfl⟩ := lift_field h hd j mj
  obtain ⟨b, rfl⟩ := lift_field h hd b mb
  obtain ⟨Y, rfl⟩ := lift_field h hd Y mY
  obtain ⟨E, rfl⟩ := lift_field h hd E mE
  obtain ⟨u, hu, eu⟩ := image_pack h hd j b Y E
  rw [← eu]
  apply graph_mono (height_le H h)
  apply (hd.comparison_iff h w u).mpr
  rw [hw, hu]
  exact q.2 _ _ _ _ ((transfer j b Y E).mpr e)

theorem qualifies_congr {G G' x : Obj β}
    (r : ∀ u, Mem u x → ∀ z, RowAt G u z ↔ RowAt G' u z) (I i a X D : Obj β) :
    Qualifies I x G i a X D ↔ Qualifies I x G' i a X D := by
  unfold Qualifies
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro c
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  rw [r u (c.1 u hu)]

theorem first_congr {G G' x : Obj β}
    (r : ∀ u, Mem u x → ∀ z, RowAt G u z ↔ RowAt G' u z) (i a X D : Obj β) :
    First h x G i a X D ↔ First h x G' i a X D := by
  simp only [First, qualifies_congr r]

end
end OrdinalRecursion.Marked
