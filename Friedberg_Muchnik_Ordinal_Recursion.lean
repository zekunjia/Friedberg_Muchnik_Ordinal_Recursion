module

public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephIndex
public import Friedberg_Muchnik_Ordinal_Recursion.Examples.Separation -- shake: keep
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Graph
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Subset
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Certified
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ExternalPermissions
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanQueries
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanSplitting
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelRowDecode
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelSplitting
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPrescribed
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalSplitting
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalTuples
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PartialRun
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Prediction
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.SacksSplitting
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.SmallEnumeration
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Sparse
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.SupportEnumeration

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order

universe u

/-- For every nonzero limit ordinal β, there are two β-r.e. subsets of `S_β`
such that neither is strongly β-reducible to the other. -/
theorem exists_strongly_incomparable (β : Ordinal.{u}) (h : IsSuccLimit β) :
    ∃ X Y : Obj β → Prop, Native1 Mem X ∧ Native1 Mem Y ∧
      ¬ Strong Mem X Y ∧ ¬ Strong Mem Y X := by
  obtain ⟨A, r, d⟩ := strong_incomparability β h
  exact ⟨A false, A true, r false, r true, d false, d true⟩

/-- Suppose β is a nonzero limit ordinal with `cf_Σ₁(β) < β∗` and `cf^β_Σ₁(β∗) < β∗`.
There are two β-r.e. subsets of the projectum β∗, each containing 0 and omitting 1,
such that every proposed strong reduction in either direction fails on some positive
input `(P, ∅)` with `P ∈ S_β`, `P ⊆ β∗` and `otp(P) = β∗`. -/
theorem exists_full_support_disagreement (β : Ordinal.{u}) (h : IsSuccLimit β)
    (hc : sigmaOneCof β < projectum β) (hd : projectumCof β < projectum β) :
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
