module

public import Friedberg_Muchnik_Ordinal_Recursion.AlephIndex
public import Friedberg_Muchnik_Ordinal_Recursion.AllocationRegular
public import Friedberg_Muchnik_Ordinal_Recursion.LongAllRequests
public import Friedberg_Muchnik_Ordinal_Recursion.RegularGraph
public import Friedberg_Muchnik_Ordinal_Recursion.RegularSubset

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order

universe u

/-- At every nonzero limit ordinal β there are two β-r.e. sets such that
neither is strongly β-reducible to the other. -/
theorem exists_strongly_incomparable (β : Ordinal.{u}) (h : IsSuccLimit β) :
    ∃ X Y : Obj β → Prop, Native1 Mem X ∧ Native1 Mem Y ∧
      ¬ Strong Mem X Y ∧ ¬ Strong Mem Y X := by
  obtain ⟨A, r, d⟩ := strong_incomparability β h
  exact ⟨A false, A true, r false, r true, d false, d true⟩

/-- Let p be the projectum of β. Suppose the least domains of Σ₁ cofinal maps
into β and p are both below p. There are two β-r.e. subsets of p, each containing
0 and omitting 1, such that every proposed strong reduction in either direction
fails on some (P, ∅) with P an internal subset of p of order type p. -/
theorem exists_full_support_disagreement (β : Ordinal.{u}) (h : IsSuccLimit β)
    (hc : c β < projectum β) (hd : d β < projectum β) :
    ∃ A : Bool → Obj β → Prop,
      (∀ i, Native1 Mem (A i) ∧ (∀ x, A i x → Cut (projectum β) x) ∧
        A i (zeroObj h) ∧ ¬ A i (oneObj h)) ∧
      ∀ (i : Bool) (T : Obj β → Obj β → Obj β → Obj β → Prop), Native4 Mem T →
        ∃ P : Obj β, P.val ⊆ (projectum β).toZFSet ∧ OrderType.length P = projectum β ∧
          ¬ ((∀ x, Mem x P → A i x) ↔
            ∃ U V : Obj β, T P (ops h).empty U V ∧ H Mem (A (!i)) U V) := by
  obtain ⟨A, norm, all⟩ := exists_pair_for_all_families h ⟨hc, hd⟩
  refine ⟨A, norm, ?_⟩
  intro i T ht
  have t := @Term.coord (Obj β) 5
  have nf : Native5 Mem (fun _ P N U V => T P N U V) := ht.apply (t 1) (t 2) (t 3) (t 4)
  obtain ⟨P, hp, fail⟩ := all _ nf i (ops h).empty
  have sub : OrderType.Below P := by
    intro x hx
    obtain ⟨f, _, spec⟩ := hp
    obtain ⟨ξ, rfl⟩ := (spec x).mp hx
    exact toZFSet_mem_toZFSet_iff.mpr (f ξ).property
  exact ⟨P, sub, (OrderType.fullSupport_iff h ⟨hc, hd⟩ sub).mp hp, fail⟩

end OrdinalRecursion
