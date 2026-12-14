module

public import Friedberg_Muchnik_Ordinal_Recursion.Endpoints
public import Friedberg_Muchnik_Ordinal_Recursion.High
public import Friedberg_Muchnik_Ordinal_Recursion.HighSolution
public import Friedberg_Muchnik_Ordinal_Recursion.InternalCardinals
public import Friedberg_Muchnik_Ordinal_Recursion.Diagonal
public import Friedberg_Muchnik_Ordinal_Recursion.NativeTrace
public import Friedberg_Muchnik_Ordinal_Recursion.ShortSolution
public import Friedberg_Muchnik_Ordinal_Recursion.LongRunExists
public import Friedberg_Muchnik_Ordinal_Recursion.LongConsequences

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β}

def FullSupportDisagreement : Prop :=
  ∀ (β : Ordinal.{u}) (h : IsSuccLimit β), CofBelow β → DisagreementAt h (codedTable h)

structure Setup (β : Ordinal.{u}) : Prop where
  low : CofBelow β
  proper : projectum β < β
  omega : ω < projectum β
  p_cardinal : MCardinal β (projectum β)
  c_cardinal : MCardinal β (c β)
  d_cardinal : MCardinal β (d β)
  names : HasNames β
  cofinal : StrictCofinal β (kappa β)
  enumerating : StrictList β (theta β)
  kappa_bound : kappa β ≤ d β
  theta_bound : theta β ≤ projectum β

theorem setup_of_presentation (h : IsSuccLimit β) (l : CofBelow β)
    (hp : projectum β < β) (names : HasNames β) : Setup β := by
  obtain ⟨p, hc, hd⟩ := l.infinite_mCardinals h hp
  exact ⟨l, hp, l.omega_lt h, p.2, hc.2, hd.2, names, kappa_spec h, theta_spec h names,
    kappa_le h, theta_le h names⟩

theorem CofBelow.setup (h : IsSuccLimit β) (l : CofBelow β) : Setup β :=
  setup_of_presentation h l (l.proper h) (names h)

theorem Long.long_solution (h : IsSuccLimit β) (l : CofBelow β) (s : kappa β < theta β) :
    DisagreementAt h (codedTable h) := by
  obtain ⟨ρ, ⟨t⟩⟩ := Long.system_exists h l s
  obtain ⟨D⟩ := Long.displays h l s
  obtain ⟨R, A, r⟩ := Long.Run.exists_run t D
  exact r.result

theorem incomparable_short (h : IsSuccLimit β) (l : CofBelow β) (s : theta β ≤ kappa β) :
    IncomparableAt β :=
  (Short.short_solution h l s).incomparable (codedTable_spec h).2

theorem incomparable_of_not_cof_below (h : IsSuccLimit β) (l : ¬ CofBelow β) : IncomparableAt β := by
  rcases le_or_gt (projectum β) (c β) with t | t
  · exact incomparable_high h t
  · exact incomparable_regular h t ((d_le h).eq_or_lt.resolve_right fun u => l ⟨t, u⟩)

theorem incomparability_of_full_support_disagreement (b : FullSupportDisagreement.{u}) :
    StrongIncomparability.{u} := by
  intro β h
  by_cases l : CofBelow β
  · exact (b β h l).incomparable (codedTable_spec h).2
  · exact incomparable_of_not_cof_below h l

theorem full_support_disagreement : FullSupportDisagreement.{u} := by
  intro β h l
  rcases le_or_gt (theta β) (kappa β) with small | large
  · exact Short.short_solution h l small
  · exact Long.long_solution h l large

theorem strong_incomparability : StrongIncomparability.{u} :=
  incomparability_of_full_support_disagreement full_support_disagreement

theorem exists_pair_for_all_families (h : IsSuccLimit β) (l : CofBelow β) :
    ∃ A, Normalized h A ∧ ∀ V : MixedFamily β, Native5 Mem V →
      Disagreements Mem V (ops h).empty (FullSupport (projectum β)) A := by
  obtain ⟨A, norm, diff⟩ := full_support_disagreement β h l
  exact ⟨A, norm, fun _ v => diff.transfer (codedTable_spec h).2 v⟩

theorem exists_pair_for_universal_relation (β : Ordinal.{u}) (h : IsSuccLimit β)
    (hc : c β < projectum β) (hd : d β < projectum β) :
    ∃ A : Bool → Obj β → Prop,
      (∀ i, Native1 Mem (A i) ∧ (∀ x, A i x → Cut (projectum β) x) ∧
        A i (zeroObj h) ∧ ¬ A i (oneObj h)) ∧
      ∀ (i : Bool) (e : Obj β), ∃ P : Obj β, FullSupport (projectum β) P ∧
        ¬ ((∀ x, Mem x P → A i x) ↔
          ∃ U V : Obj β, codedTable h e P (ops h).empty U V ∧ H Mem (A (!i)) U V) :=
  full_support_disagreement β h ⟨hc, hd⟩

open Eval in
/-- When the Σ₁ cofinalities of β and its projectum p are below p, the same pair of β-r.e.
subsets of p witnesses failure on inputs (P, ∅) of order type p for every Σ₁ evaluator. -/
theorem exists_pair_for_all_evaluators (β : Ordinal.{u}) (h : IsSuccLimit β)
    (hc : c β < projectum β) (hd : d β < projectum β) :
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
  let F : MixedFamily β := fun z a b c d => W z (pair a (pair b (pair c d)))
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
