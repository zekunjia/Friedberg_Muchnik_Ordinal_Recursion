module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Solution
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.Consequences
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.Existence
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Solution
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Machine.Solution

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β}

def FullSupportDisagreement : Prop :=
  ∀ (β : Ordinal.{u}) (h : IsSuccLimit β), CofBelow β → DisagreementAt h (codedTable h)

theorem Long.solution (h : IsSuccLimit β) (l : CofBelow β) (s : kappa β < theta β) :
    DisagreementAt h (codedTable h) := by
  obtain ⟨ρ, ⟨t⟩⟩ := Long.system_exists h l s
  obtain ⟨D⟩ := Long.displays h l s
  obtain ⟨R, A, r⟩ := Long.Run.exists_run t D
  exact r.result

theorem incomparable_of_not_cof_below (h : IsSuccLimit β) (l : ¬ CofBelow β) :
    IncomparableAt β := by
  rcases le_or_gt (projectum β) (sigmaOneCof β) with t | t
  · exact incomparable_high h t
  · exact incomparable_regular h t ((projectumCof_le h).eq_or_lt.resolve_right fun u => l ⟨t, u⟩)

theorem incomparability_of_full_support_disagreement (b : FullSupportDisagreement.{u}) :
    StrongIncomparability.{u} := by
  intro β h
  by_cases l : CofBelow β
  · exact (b β h l).incomparable (codedTable_spec h).2
  · exact incomparable_of_not_cof_below h l

theorem full_support_disagreement : FullSupportDisagreement.{u} := by
  intro β h l
  rcases le_or_gt (theta β) (kappa β) with small | large
  · exact Short.solution h l small
  · exact Long.solution h l large

theorem strong_incomparability : StrongIncomparability.{u} :=
  incomparability_of_full_support_disagreement full_support_disagreement

theorem exists_pair_for_all_families (h : IsSuccLimit β) (l : CofBelow β) :
    ∃ A, Normalized h A ∧ ∀ V : ObjRel5 β, Native5 Mem V →
      Disagreements Mem V (ops h).empty (FullSupport (projectum β)) A := by
  obtain ⟨A, norm, diff⟩ := full_support_disagreement β h l
  exact ⟨A, norm, fun _ v => diff.transfer (codedTable_spec h).2 v⟩

theorem exists_pair_for_universal_relation (β : Ordinal.{u}) (h : IsSuccLimit β)
    (hc : sigmaOneCof β < projectum β) (hd : projectumCof β < projectum β) :
    ∃ A : Bool → Obj β → Prop,
      (∀ i, Native1 Mem (A i) ∧ (∀ x, A i x → Cut (projectum β) x) ∧
        A i (zeroObj h) ∧ ¬ A i (oneObj h)) ∧
      ∀ (i : Bool) (e : Obj β), ∃ P : Obj β, FullSupport (projectum β) P ∧
        ¬ ((∀ x, Mem x P → A i x) ↔
          ∃ U V : Obj β, codedTable h e P (ops h).empty U V ∧ H Mem (A (!i)) U V) :=
  full_support_disagreement β h ⟨hc, hd⟩

open Eval in
/-- Suppose β is a nonzero limit ordinal with `cf_Σ₁(β) < β∗` and `cf^β_Σ₁(β∗) < β∗`.
There are two β-r.e. subsets of β∗, each containing 0 and omitting 1, such that for every
binary Σ₁ relation `W` on `S_β` and every `e ∈ S_β`, the proposed strong reduction defined by
`T(P, N, U, V) ↔ W(e, ⟨P, N, U, V⟩)` fails in each direction on a positive input `(P, ∅)`
with `P ∈ S_β`, `P ⊆ β∗` and `otp(P) = β∗`. -/
theorem exists_pair_for_all_evaluators (β : Ordinal.{u}) (h : IsSuccLimit β)
    (hc : sigmaOneCof β < projectum β) (hd : projectumCof β < projectum β) :
    ∃ A, Normalized h A ∧
      ∀ W : Obj β → Obj β → Prop, Native2 Mem W →
      ∀ (i : Bool) (e : Obj β), ∃ P : Obj β,
        P.val ⊆ (projectum β).toZFSet ∧ OrderType.length P = projectum β ∧
        ¬ ((∀ x, Mem x P → A i x) ↔
          ∃ U V : Obj β, W e (pair P (pair (ops h).empty (pair U V))) ∧
            H Mem (A (!i)) U V) := by
  obtain ⟨A, norm, all⟩ := exists_pair_for_all_families h ⟨hc, hd⟩
  refine ⟨A, norm, ?_⟩
  intro W w i e
  let F : ObjRel5 β := fun z a b c d => W z (pair a (pair b (pair c d)))
  have nf : Native5 Mem F := by
    have t := @Term.coord (Obj β) 5
    have last := simple_pair (t 3).lift.simple (t 4).lift.simple
    have tail := simple_pair (t 2).lift.simple last
    have q := Term.last.simple.eq (simple_pair (t 1).lift.simple tail)
    exact ((SigmaOne.matrix q).conj (w.apply (t 0).lift .last)).ex.congr
      (by intro a; simp [F])
  obtain ⟨P, p, ne⟩ := all F nf i e
  have sub : OrderType.Below P := by
    intro x hx
    obtain ⟨f, _, spec⟩ := p
    obtain ⟨ξ, rfl⟩ := (spec x).mp hx
    exact toZFSet_mem_toZFSet_iff.mpr (f ξ).property
  exact ⟨P, sub, (OrderType.fullSupport_iff h ⟨hc, hd⟩ sub).mp p, ne⟩

end OrdinalRecursion
