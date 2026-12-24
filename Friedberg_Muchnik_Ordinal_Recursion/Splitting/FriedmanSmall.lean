module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.CardinalReflection
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanOrdinal

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet Pairing

universe u
variable {β δ : Ordinal.{u}} {X : ZFSet.{u}}

theorem small_transitive (h : IsSuccLimit β) (b : alpha < β) (d : δ < alpha)
    {D T : Obj β} (tr : D.val.IsTransitive) (t : InjectionTable D (point h (d.trans b)) T) :
    D.val ∈ S alpha := by
  obtain ⟨i, hi, a⟩ := cofinal d
  have lt := alephL_lt.mpr hi
  have l := (alephL_mem i).2.limit (alephL_mem i).1
  have m := (alephL_mem i).2 _ h (lt.trans b)
  have cl : ClosedPairs (alephL i) := fun _ _ => code_lt_cardinal h m (alephL_mem i).1
  let C := point h (d.trans b)
  obtain ⟨H, hull, seed, c, E, n, dom, s, all⟩ :=
    small_hull_parameters h (uniformization h) m.1 l cl ![D, C]
  have base (z : Obj β) (hz : Mem z C) : z ∈ H := by
    obtain ⟨j, hj, rfl⟩ := (cut_iff h (d.trans b).le _).mp hz
    exact seed _ ((toZFSet_mem_S l).mpr (hj.trans a))
  have fixed := Hull.fixed_base tr (hull.recover_members (D := D) (c 0) (c 1) base ⟨T, t⟩)
  have eq := Hull.fixed_subset (H := H) (x := D) (c 0) fixed
  have low := SmallListing.height_lt_cardinal h (uniformization h) hull.height_limit
    (Hull.height_le H h) (alpha_card _ h b) lt
    (lt.trans_le (alpha_card.le_projectum h b.le)) n dom s all
  have mem := Hull.collapse_mem_range (H := H) ⟨D, c 0⟩
  rw [hull.condensation h, eq] at mem
  exact S_mono low.le mem

/-- A transitive set containing X has a constructible injection into an ordinal below α. -/
def HereditarilySmall (X : ZFSet.{u}) : Prop :=
  ∃ β, ∃ h : IsSuccLimit β, ∃ b : alpha < β, ∃ δ, ∃ d : δ < alpha,
    ∃ D T : Obj β, X ∈ D.val ∧ D.val.IsTransitive ∧ InjectionTable D (point h (d.trans b)) T

theorem hereditarilySmall_iff : HereditarilySmall X ↔ X ∈ S alpha := by
  constructor
  · rintro ⟨β, h, b, δ, d, D, T, e, t, i⟩
    exact (S_transitive _).mem_trans e (small_transitive h b d t i)
  · intro m
    obtain ⟨ν, n, p⟩ := mem_fine alpha_limit ⟨X, m⟩
    obtain ⟨i, hi, lt⟩ := cofinal n
    have l := (alephL_mem i).2.limit (alephL_mem i).1
    have b := alephL_lt.mpr hi
    let D : Obj height := ⟨S (alephL i), by
      rw [← C_eq_S l]
      exact (C_mem_S limit).mpr (b.trans proper)⟩
    obtain ⟨T, t⟩ := ranks_of_level limit l (b.trans proper) (P := D) (fun _ a => a)
    refine ⟨height, limit, proper, _, b, D, T, ?_, S_transitive _, t⟩
    change X ∈ S (alephL i)
    rw [← C_eq_S l]
    exact C_mono lt.le p

end
end OrdinalRecursion.Splitting.Friedman
