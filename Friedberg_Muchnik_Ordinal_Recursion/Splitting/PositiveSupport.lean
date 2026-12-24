module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.CardinalEnumeration
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Grid
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.HalfJump

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β ρ : Ordinal.{u}} {P D I : Obj β} {X A : Obj β → Prop}
  {E : Obj β → Obj β → Prop} {F : Obj β → Obj β → Obj β → Prop}

theorem Fits.collects (h : IsSuccLimit β) (p : Fits (sigmaOneCof β) P) :
    LocalCollection.Collects P := by
  let : Nonempty (Obj β) := ⟨P⟩
  obtain ⟨t, G, ct, j⟩ := p
  obtain ⟨δ, d, rfl⟩ := (cut_iff h (sigmaOneCof_le h) t).1 ct
  intro E n tot
  let R := fun k y => (¬ ∃ x, Mem x P ∧ RowAt G x k) ∨
    ∃ x, Mem x P ∧ RowAt G x k ∧ E x y
  have r : Native2 Mem R := by
    have c := @Term.coord (Obj β) 2
    have m := Bounded.rowAt (.param G) .last (c 0).lift
    have no := ((Term.param P).simple.bex m).neg
    exact (SigmaOne.matrix no).disj (((SigmaOne.matrix (.mem .last (.param P))).conj
      ((SigmaOne.matrix m).conj (n.apply .last (c 1).lift))).ex)
  obtain ⟨W, w⟩ := proper_native_collection h d r (fun k _ => by
    by_cases a : ∃ x, Mem x P ∧ RowAt G x k
    · obtain ⟨x, hx, f⟩ := a
      obtain ⟨y, m⟩ := tot x hx
      exact ⟨y, .inr ⟨x, hx, f, m⟩⟩
    · exact ⟨P, .inl a⟩)
  refine ⟨W, fun x hx => ?_⟩
  obtain ⟨k, hk, e⟩ := j.1 x hx
  obtain ⟨y, hy, m⟩ := w k hk
  obtain ⟨z, hz, f, a⟩ := m.resolve_left (fun no => no ⟨x, hx, e⟩)
  exact ⟨y, hy, ((j.2 z hz x hx k hk k hk f e).2 rfl) ▸ a⟩

theorem native_short_test (h : IsSuccLimit β) (a : Native1 Mem A) :
    Native1 Mem (fun P => Fits (sigmaOneCof β) P ∧ positive A P) :=
  bounded_forall_on h (fits_native h (sigmaOneCof_le h)) (fun _ m => m.collects h)
    (.coord 0) (a.apply .last)

theorem large_support (h : IsSuccLimit β) (a : Native1 Mem A)
    (wk : Weak Mem (diagonal h) X) (q : ¬ Strong Mem A X) :
    ∃ P, positive A P ∧ ¬ Fits (max (projectum β) (sigmaOneCof β)) P := by
  by_contra bad
  apply q
  apply Separate.strong (ops h)
  refine ⟨test_of_strict h wk ?_, test_of_strict h wk (strict_negative a)⟩
  have z (P) (m : positive A P) : Fits (max (projectum β) (sigmaOneCof β)) P :=
    Classical.byContradiction fun e => bad ⟨P, m, e⟩
  rcases lt_or_ge (sigmaOneCof β) (projectum β) with l | l
  · rw [max_eq_left l.le] at z
    exact (strict_small_positive h l a).congr fun w => and_iff_right_of_imp (z (w 0))
  · rw [max_eq_right l] at z
    exact (SigmaOne.strict (native_short_test h a)).congr
      fun w => and_iff_right_of_imp (z (w 0))

theorem grid_of_large_support (h : IsSuccLimit β) (hc : sigmaOneCof β < β)
    (a : Native1 Mem A) (wk : Weak Mem (diagonal h) X) (q : ¬ Strong Mem A X)
    (localize : ∀ P, positive A P → ∃ μ, ∃ t : μ < β,
      IsSuccLimit μ ∧ RelationBound β μ ∧ ∃ J, InjectionTable P (point h t) J) :
    ∃ P G, positive A P ∧ InjectionTable (productObj (point h (proper_projectum h hc))
        (point h hc)) P G := by
  obtain ⟨P, p, no⟩ := large_support h a wk q
  have hp := proper_projectum h hc
  have z : MCardinal β (max (projectum β) (sigmaOneCof β)) := by
    rcases le_total (projectum β) (sigmaOneCof β) with u | v
    · rw [max_eq_right u]
      exact sigmaOneCof_mCardinal h hc
    · rw [max_eq_left v]
      exact projectum_mCardinal h hp
  obtain ⟨_, g⟩ := grid_injection h z (le_max_left _ _) (le_max_right _ _)
  obtain ⟨μ, b, l, r, J, j⟩ := localize P p
  obtain ⟨_, b⟩ := (injection_comparison h z.1 b l r j).resolve_left no
  obtain ⟨G, f⟩ := g.compose b
  exact ⟨P, G, p, f⟩

/-- At a limit of nonzero limit ordinals of non-full Σ₁-cofinality,
a β-r.e. source not strongly reducible to the half-jump has a fixed
subset in Sβ with a recursive partition whose substitution adds the
half-jump to the strong degree of both pieces of every β-r.e. partition. -/
theorem modify_at_limit_levels (h : IsSuccLimit β) (ll : LimitLevels β)
    (hc : sigmaOneCof β < β) (a : Native1 Mem A) (n : Native1 Mem X)
    (m : Native1 Mem (fun x => ¬ X x)) (wk : Weak Mem (diagonal h) X) (q : ¬ Strong Mem A X) :
    ∃ P R, positive A P ∧ Partition (fun x => Mem x P) R ∧
      (∀ i, Native1 Mem (fun x => ¬ R i x) ∧ SameDegree (R i) X) ∧
      ∀ Y, Partition A Y →
        ∀ i, SameDegree (fun x => (Y i x ∧ ¬ Mem x P) ∨ R i x) (join h X (Y i)) := by
  have k (P : Obj β) (_ : positive A P) : ∃ μ, ∃ t : μ < β, IsSuccLimit μ ∧
      RelationBound β μ ∧ ∃ J, InjectionTable P (point h t) J := by
    obtain ⟨μ, t, u, z⟩ := ll.inject h P
    exact ⟨_, t.1, t.isSuccLimit h u, ll.relationBound h t u, z⟩
  obtain ⟨P, _, p, g⟩ := grid_of_large_support h hc a wk q k
  obtain ⟨R, r⟩ := modify_on_grid h hc (proper_projectum h hc) n m wk g p
  exact ⟨_, _, p, r⟩

theorem modify_on_projectum_level (h : IsSuccLimit β) (hc : sigmaOneCof β < β)
    (a : Native1 Mem A) (sub : ∀ x, A x → x.val ∈ S (projectum β))
    (n : Native1 Mem X) (m : Native1 Mem (fun x => ¬ X x)) (wk : Weak Mem (diagonal h) X)
    (q : ¬ Strong Mem A X) :
    ∃ P R, positive A P ∧ Partition (fun x => Mem x P) R ∧
      (∀ i, Native1 Mem (fun x => ¬ R i x) ∧ SameDegree (R i) X) ∧
      ∀ Y, Partition A Y →
        ∀ i, SameDegree (fun x => (Y i x ∧ ¬ Mem x P) ∨ R i x) (join h X (Y i)) := by
  have hp := proper_projectum h hc
  have k (P : Obj β) (p : positive A P) : ∃ μ, ∃ t : μ < β, IsSuccLimit μ ∧
      RelationBound β μ ∧ ∃ J, InjectionTable P (point h t) J :=
    ⟨_, hp, projectum_limit h, projectum_relationBound h hp,
      ranks_of_level h (projectum_limit h) hp fun _ e => sub _ (p (objOfMem (y := P) e) e)⟩
  obtain ⟨P, _, p, g⟩ := grid_of_large_support h hc a wk q k
  obtain ⟨R, r⟩ := modify_on_grid h hc hp n m wk g p
  exact ⟨_, _, p, r⟩

end OrdinalRecursion.Splitting
