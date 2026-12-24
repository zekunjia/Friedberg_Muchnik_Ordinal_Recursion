module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PositiveSupport
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.BlockCofinality
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.CountableSelection
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FreshRanks
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularRanks

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}} {A D : Obj β → Prop} {X : Bool → Obj β → Prop}

/-- If β is not Σ₁-regular and a β-r.e. set A is not strongly reducible
to the half-jump D, a fixed subset P of A in Sβ admits a β-recursive
partition. Substituting its two pieces for the parts of any β-r.e.
partition of A inside P joins D to both strong degrees. -/
theorem modify (h : IsSuccLimit β) (hc : sigmaOneCof β < β) (a : Native1 Mem A)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) (q : ¬ Strong Mem A D) :
    ∃ P R, positive A P ∧ Partition (fun x => Mem x P) R ∧
      (∀ i, Native1 Mem (fun x => ¬ R i x) ∧ SameDegree (R i) D) ∧
      ∀ X, Partition A X →
        ∀ i, SameDegree (fun x => (X i x ∧ ¬ Mem x P) ∨ R i x) (join h D (X i)) := by
  rcases lt_or_ge (sigmaOneCof β) (projectum β) with l | l
  · rcases (projectumCof_le h).eq_or_lt with hd | hd
    · exact modify_regular_projectum h l hd a n m wk q
    · exact modify_strict_cofinalities h ⟨l, hd⟩ a n m wk q
  by_cases ll : LimitLevels β
  · exact modify_at_limit_levels h ll hc a n m wk q
  have w := (omega0_le_of_isSuccLimit (sigmaOneCof_limit h)).trans_lt hc
  obtain ⟨γ, b, g, eq⟩ := BlockCover.last_block h w ll
  have c := BlockCover.cof h b eq
  obtain ⟨P, p, no⟩ := large_support h a wk q
  rw [max_eq_right l, c] at no
  obtain ⟨_, k⟩ := BlockCover.infinite h g b w eq P no
  have hw : MCardinal β ω := c ▸ sigmaOneCof_mCardinal h hc
  obtain ⟨_, j⟩ := grid_injection h hw (l.trans_eq c) c.le
  obtain ⟨_, r⟩ := j.compose k
  obtain ⟨R, t⟩ := modify_on_grid h hc (l.trans_lt hc) n m wk r p
  exact ⟨P, R, p, t⟩

theorem modify_partition (h : IsSuccLimit β) (hc : sigmaOneCof β < β) (a : Native1 Mem A)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) (q : ¬ Strong Mem A D) (s : Partition A X) :
    ∃ Y, Partition A Y ∧ ∀ i, SameDegree (Y i) (join h D (X i)) := by
  obtain ⟨P, R, p, r, _, k⟩ := modify h hc a n m wk q
  have rest : Partition (fun x => A x ∧ ¬ Mem x P) (fun i x => X i x ∧ ¬ Mem x P) := by
    have t := (nativeTrace_mem P).complement
    refine ⟨fun i => SigmaOne.conj (s.native i) (t.signs h).1, fun x => ?_,
      fun x u v => s.disjoint x u.1 v.1⟩
    rw [s.cover x, or_and_right]
  exact ⟨_, partition_adjoin h p rest r, k X s⟩

end OrdinalRecursion.Splitting
