module

public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmegaOne.Ranking

namespace OrdinalRecursion.AlephOmegaOne

@[expose] public section

open Ordinal Order ZFSet
open Eval (pair pair_eq)

universe u

variable {γ μ : Ordinal.{u}}

theorem pack (v : Constructible.{u}) (m : IsSuccLimit μ) (l : μ < top)
    (P : Obj height.{u} → Prop) (bound : ∀ x, P x → x.val ∈ S μ) :
    ∃ T : Obj height.{u}, ∀ x, Mem x T ↔ P x := by
  let X := ZFSet.sep (fun z => ∃ x, x.val = z ∧ P x) (S μ)
  have mem : X ∈ S top := small v m l fun _ hz => (mem_sep.mp hz).1
  refine ⟨⟨X, S_mono below.le mem⟩, fun x => ?_⟩
  change x.val ∈ X ↔ P x
  unfold X
  rw [mem_sep]
  exact ⟨fun ⟨_, y, e, g⟩ => (Subtype.ext e : y = x) ▸ g, fun g => ⟨bound x g, x, rfl, g⟩⟩

def Reads (T W i X : Obj height.{u}) : Prop := Mem (pair W (pair i X)) T

def Sub (X D : Obj height.{u}) : Prop := ∀ k, Mem k X → Mem k D

theorem sub_iff (X D : Obj height.{u}) : Sub X D ↔ X.val ⊆ D.val :=
  ⟨fun s _ h => s (objOfMem (y := X) h) h, fun s _ h => s h⟩

def Table (D T : Obj height.{u}) : Prop :=
  (∀ W, Mem W level → ∀ i, Mem i D → ∀ X, Mem X level → ∀ Y, Mem Y level →
    Reads T W i X → Reads T W i Y → X = Y) ∧
  ∀ X, Mem X level → ∀ Y, Mem Y level → Sub X D → Sub Y D →
    ∃ i, Mem i D ∧ (Reads T X i Y ∨ Reads T Y i X)

theorem table_exists (v : Constructible.{u}) (hg : γ < ω₁) :
    ∃ T, Table (segment hg) T := by
  obtain ⟨r⟩ := rank_exists v γ
  let R : Ranking γ := ⟨r, fun j => Classical.choice (shorter j)⟩
  let P := fun z => ∃ W i X, z = pair W (pair i X) ∧ R.Reads W i X
  have l := cut_lt_top.mpr (omega_one_limit.succ_lt hg)
  obtain ⟨T, t⟩ := pack v (cut_limit (succ γ)) l P (by
    rintro z ⟨W, i, X, rfl, a, b, h, rfl, e, rfl⟩
    have m : i.val ∈ S (cut (succ γ)) := by
      rw [e, toZFSet_mem_S (cut_limit _)]
      exact (R.index _ _).property.trans (cut_lt_cut.mpr (lt_succ _))
    exact pair_mem_S (trace_small v a.property) (pair_mem_S m (trace_small v b.property)))
  have read (W i X) : Reads T W i X ↔ R.Reads W i X := by
    rw [Reads, t]
    constructor
    · rintro ⟨U, j, Y, e, h⟩
      obtain ⟨rfl, g⟩ := pair_eq.mp e
      obtain ⟨rfl, rfl⟩ := pair_eq.mp g
      exact h
    · exact fun a => ⟨W, i, X, rfl, a⟩
  refine ⟨T, fun W _ i _ X _ Y _ a b => R.unique ((read _ _ _).mp a) ((read _ _ _).mp b), ?_⟩
  intro X _ Y _ a b
  let x : Subsets γ := ⟨X, (sub_iff _ _).mp a⟩
  let y : Subsets γ := ⟨Y, (sub_iff _ _).mp b⟩
  rcases le_total (R.rank x) (R.rank y) with h | h
  · obtain ⟨i, hi, g⟩ := R.recover hg y x h
    exact ⟨i, hi, .inr ((read _ _ _).mpr g)⟩
  · obtain ⟨i, hi, g⟩ := R.recover hg x y h
    exact ⟨i, hi, .inl ((read _ _ _).mpr g)⟩

end
end OrdinalRecursion.AlephOmegaOne
