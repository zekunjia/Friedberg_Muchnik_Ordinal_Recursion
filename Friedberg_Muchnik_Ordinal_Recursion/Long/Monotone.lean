module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Large

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet OrderType Schedule

universe u

variable {β δ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {z i U W : Obj β} {L : ObjRel4 β} {T : Ordinal.{u} → Ordinal.{u}}
  {n m : StrictCofinalityIndex β}

theorem inclusion (sub : ∀ x, Mem x U → Mem x W) : ∃ H, InjectionTable U W H := by
  let P := fun x y => Mem x U ∧ x = y
  have t := @Term.coord (Obj β) 2
  have b : Bounded Mem (coords 2) (fun a => P (a 0) (a 1)) :=
    (Bounded.mem (t 0) (.param U)).conj (.eq (t 0) (t 1))
  obtain ⟨H, _, r⟩ := internal_relation (E := P) (X := U) (Y := W) b
    (fun x _ g => ⟨g.1, g.2 ▸ sub x g.1⟩)
  refine ⟨H, fun x hx => ⟨x, sub x hx, (r x x).mpr ⟨hx, rfl⟩⟩, ?_⟩
  intro x _ y _ a _ b _ m q
  rw [((r _ _).mp m).2, ((r _ _).mp q).2]

theorem long_mono (h : IsSuccLimit β) (l : CofBelow β) (cu : Below U) (cw : Below W)
    (sub : ∀ x, Mem x U → Mem x W) (mc : MCardinal β δ)
    (p : LongEnough U (point h mc.1)) : LongEnough W (point h mc.1) := by
  obtain ⟨_, e⟩ := (longEnough_iff_injection h l cu mc).mp p
  obtain ⟨_, r⟩ := inclusion sub
  exact (longEnough_iff_injection h l cw mc).mpr (e.compose r)

theorem size_mono (s : RegularScale β T) (le : n ≤ m)
    {C : Obj β} (e : Batch.Size h l T (obj h n) C) :
    ∃ D, Batch.Size h l T (obj h m) D ∧ C.val ⊆ D.val := by
  by_cases t : projectumCof β < theta β
  · have cn := n.property.trans_le (kappa_le h)
    have cm := m.property.trans_le (kappa_le h)
    have a : Graph (projectumCof β) T (obj h n) C :=
      by simpa only [Batch.Size, t, ↓reduceIte] using e
    have g : C = point h ((s.native.maps _ cn).trans_le (projectum_le h)) :=
      a.right_unique ⟨_, cn, rfl, rfl⟩
    subst C
    refine ⟨point h ((s.native.maps _ cm).trans_le (projectum_le h)), ?_,
      toZFSet_subset_toZFSet_iff.mpr (s.mono cn cm le)⟩
    simp only [Batch.Size, t, ↓reduceIte]
    exact ⟨_, cm, rfl, rfl⟩
  · simp only [Batch.Size, t, ↓reduceIte] at e ⊢
    exact ⟨_, e, fun _ m => m⟩

theorem large_mono (h : IsSuccLimit β) (l : CofBelow β) (env : Single.Live h (projectum β) L)
    (s : RegularScale β T) (le : n ≤ m) (sub : ∀ x, Mem x U → Mem x W)
    (p : Batch.Large h l L T z i (obj h m) U) : Batch.Large h l L T z i (obj h n) W := by
  intro C t X c x
  obtain ⟨D, d, a⟩ := size_mono s le c
  obtain ⟨δ, mc, _, _, rfl⟩ := Batch.size_cardinal h l s d
  have g : LongEnough (meet W X) (point h mc.1) :=
    long_mono h l (meet_live h l env x U) (meet_live h l env x W)
      (fun i t => mem_meet.mpr ⟨sub i (mem_meet.mp t).1, (mem_meet.mp t).2⟩) mc (p _ _ _ d x)
  exact fun y cy => g y (a cy)

theorem large_weaken (h : IsSuccLimit β) (l : CofBelow β) (env : Single.Live h (projectum β) L)
    (s : RegularScale β T) {r : Obj β} (sub : ∀ x, Mem x U → Mem x W)
    (p : Batch.Large h l L T z i r U) : Batch.Large h l L T z i r W := by
  intro C t X c x
  obtain ⟨δ, mc, _, _, rfl⟩ := Batch.size_cardinal h l s c
  exact long_mono h l (meet_live h l env x U) (meet_live h l env x W)
    (fun i t => mem_meet.mpr ⟨sub i (mem_meet.mp t).1, (mem_meet.mp t).2⟩) mc (p _ _ _ c x)

end
end OrdinalRecursion.Long
