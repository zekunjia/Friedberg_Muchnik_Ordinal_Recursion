module

public import Friedberg_Muchnik_Ordinal_Recursion.JensenRudimentary
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Powerset

namespace OrdinalRecursion

@[expose] public section

universe u

open Order ZFSet
open scoped Ordinal

variable {x T : ZFSet.{u}}

def HereditarilyFinite (x : ZFSet.{u}) : Prop :=
  Hereditarily (fun y => (y : Set ZFSet.{u}).Finite) x

theorem RudClosed.realize_finite (h : RudClosed T) (h0 : (∅ : ZFSet) ∈ T)
    {s : Set ZFSet.{u}} (hs : s.Finite) (ht : s ⊆ T) :
    ∃ y ∈ T, (y : Set ZFSet.{u}) = s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨∅, h0, coe_empty⟩
  | @insert a s _ _ ih =>
    obtain ⟨ha, hs⟩ := Set.insert_subset_iff.mp ht
    obtain ⟨y, hy, rfl⟩ := ih hs
    exact ⟨Insert.insert a y, h.insert ha hy, coe_insert _ _⟩

theorem RudClosed.finite_subset (h : RudClosed T) (h0 : (∅ : ZFSet) ∈ T)
    (hx : (x : Set ZFSet.{u}).Finite) (ht : x ⊆ T) : x ∈ T := by
  obtain ⟨y, hy, he⟩ := h.realize_finite h0 hx ht
  exact SetLike.coe_injective he ▸ hy

theorem RudClosed.hereditarilyFinite (h : RudClosed T) (h0 : (∅ : ZFSet) ∈ T)
    (hx : HereditarilyFinite x) : x ∈ T := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    exact h.finite_subset h0 hx.self (fun y hy => ih y hy (hx.mem hy))

theorem finite_rank_lt_natCast (n : ℕ) :
    {x : ZFSet.{u} | x.rank < (n : Ordinal)}.Finite := by
  induction n with
  | zero => simp
  | succ n ih =>
    let f : ZFSet.{u} → Set ZFSet.{u} := SetLike.coe
    have hinj : Function.Injective f := SetLike.coe_injective
    refine (ih.powerset.preimage hinj.injOn).subset ?_
    intro y hy
    change y.rank < (↑(n + 1) : Ordinal) at hy
    rw [Nat.cast_succ] at hy
    exact fun _ hz => rank_le_iff.mp (lt_succ_iff.mp hy) hz

theorem hereditarilyFinite_of_rank_lt (hx : x.rank < ω) : HereditarilyFinite x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hx
    apply hereditarily_iff.mpr
    refine ⟨(finite_rank_lt_natCast n).subset ?_, ?_⟩
    · intro y hy
      exact (rank_lt_of_mem hy).trans_eq hn
    · exact fun y hy => ih y hy ((rank_lt_of_mem hy).trans hx)

end

end OrdinalRecursion
