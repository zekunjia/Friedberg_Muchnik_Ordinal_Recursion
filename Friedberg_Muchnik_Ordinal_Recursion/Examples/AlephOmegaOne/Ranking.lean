module

public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmegaOne.Small

namespace OrdinalRecursion.AlephOmegaOne

@[expose] public section
open Order Ordinal Cardinal ZFSet

universe u

noncomputable abbrev height : Ordinal.{u} := top * ω

theorem limit : IsSuccLimit height.{u} := AlephHeight.limit (aleph0_le_aleph ω₁)

theorem below : top.{u} < height := AlephHeight.proper (aleph0_le_aleph ω₁)

noncomputable def level : Obj height.{u} :=
  ⟨S top, by rw [← C_eq_S top_limit]; exact (C_mem_S limit).mpr below⟩

variable {γ : Ordinal.{u}}

noncomputable def segment (hg : γ < ω₁) : Obj height :=
  point limit ((cut_lt_top.mpr hg).trans below)

abbrev Subsets (γ : Ordinal.{u}) := {X : Obj height.{u} // X.val ⊆ (cut γ).toZFSet}

theorem rank_exists (v : Constructible.{u}) (γ : Ordinal.{u}) :
    Nonempty (Subsets γ ↪ Set.Iio (cut (succ γ))) := by
  let h := cut_limit (succ γ)
  obtain ⟨E, _, s⟩ := names h
  let f : Subsets γ → Obj (cut (succ γ)) :=
    fun X => ⟨X.val.val, trace_small v X.property⟩
  have key (X : Subsets γ) : ∃ i : Set.Iio (cut (succ γ)), E (point h i.property) (f X) := by
    obtain ⟨k, e⟩ := s.onto (f X)
    obtain ⟨i, hi, rfl⟩ := (cut_iff h (projectum_le h) k).mp (s.domain _ _ e)
    exact ⟨⟨i, hi.trans_le (projectum_le h)⟩, e⟩
  choose r p using key
  refine ⟨r, ?_⟩
  intro X Y eq
  have t := p X
  rw [eq] at t
  have eqf := congrArg Subtype.val (s.single _ _ _ t (p Y))
  exact Subtype.ext (Subtype.ext eqf)

theorem shorter (j : Set.Iio (cut (succ γ))) :
    Nonempty (Set.Iio (succ j.val) ↪ Set.Iio (cut γ)) := by
  have le : (succ j.val).card ≤ aleph γ := by
    rw [Ordinal.card_le_iff, Cardinal.succ_aleph]
    exact (cut_limit (succ γ)).succ_lt j.property
  have m : #(Set.Iio (succ j.val)) ≤ #(Set.Iio (cut γ)) := by
    rw [cardinalMk_Iio, cardinalMk_Iio, Cardinal.lift_le]
    change (succ j.val).card ≤ (aleph γ).ord.card
    rw [card_ord]
    exact le
  exact m

structure Ranking (γ : Ordinal.{u}) where
  rank : Subsets γ ↪ Set.Iio (cut (succ γ))
  index : ∀ j : Set.Iio (cut (succ γ)), Set.Iio (succ j.val) ↪ Set.Iio (cut γ)

namespace Ranking

variable (r : Ranking γ)

def Reads (W : Obj height.{u}) (i X : Obj height.{u}) : Prop :=
  ∃ a b : Subsets γ, ∃ h : (r.rank b).val < succ (r.rank a).val,
    W = a.val ∧ i.val = (r.index (r.rank a) ⟨(r.rank b).val, h⟩).val.toZFSet ∧ X = b.val

theorem unique {W i X Y : Obj height.{u}} (a : r.Reads W i X) (b : r.Reads W i Y) : X = Y := by
  obtain ⟨z, x, h, rfl, t, rfl⟩ := a
  obtain ⟨w, y, k, e, f, rfl⟩ := b
  obtain rfl := Subtype.ext e
  have v := (r.index (r.rank z)).injective (Subtype.ext (toZFSet_injective (t.symm.trans f)))
  have eq := congrArg Subtype.val v
  exact congrArg Subtype.val (r.rank.injective (Subtype.ext eq))

theorem recover (hg : γ < ω₁) (a b : Subsets γ) (le : r.rank b ≤ r.rank a) :
    ∃ i, Mem i (segment hg) ∧ r.Reads a.val i b.val := by
  let u : Set.Iio (succ (r.rank a).val) :=
    ⟨(r.rank b).val, lt_succ_iff.mpr (show (r.rank b).val ≤ (r.rank a).val from le)⟩
  let i := r.index (r.rank a) u
  exact ⟨point limit (i.property.trans ((cut_lt_top.mpr hg).trans below)),
    (point_mem limit _ _).mpr i.property, a, b, u.property, rfl, rfl, rfl⟩

end Ranking

end
end OrdinalRecursion.AlephOmegaOne
