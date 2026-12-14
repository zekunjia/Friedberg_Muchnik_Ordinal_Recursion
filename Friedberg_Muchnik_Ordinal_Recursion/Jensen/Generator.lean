module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.BasisComplete
public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Graphs

namespace OrdinalRecursion

@[expose] public section

universe u v

open ZFSet

namespace FamilyBasis

theorem complete_obj {δ : Type v} {β : Ordinal.{u}} {A : (δ → Obj β) → Prop}
    (h : ∀ (i : Fin 7) (x y : δ → Obj β), A x → A y →
      A (fun w => (basisExpr i).evalObj ![x w, y w]))
    {n : ℕ} (e : RudExpr n) {a : δ → Fin n → Obj β}
    (ha : ∀ i, A (fun w => a w i)) : A (fun w => e.evalObj (a w)) := by
  let B : (δ → ZFSet.{u}) → Prop :=
    fun g => ∃ f, A f ∧ ∀ w, g w = (f w).val
  have hb : Closed B := by
    rintro i f g ⟨x, hx, hfx⟩ ⟨y, hy, hgy⟩
    refine ⟨_, h i x y hx hy, ?_⟩
    intro w
    change (basisExpr i).eval ![f w, g w] = _
    rw [hfx, hgy]
    unfold RudExpr.evalObj
    congr 1
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
  obtain ⟨f, hf, he⟩ := complete (A := B) hb e (a := fun w i => (a w i).val)
    (fun i => ⟨_, ha i, fun _ => rfl⟩)
  have he' : (fun w => e.evalObj (a w)) = f := funext fun w => Subtype.ext (he w)
  rwa [he']

end FamilyBasis

namespace RudExpr

variable {T R : ZFSet.{u}}

noncomputable def run (e : RudExpr 1) (T : ZFSet.{u}) := e.eval ![T]

theorem run_mem {e : RudExpr 1} (h : RudClosed R) (ht : T ∈ R) : e.run T ∈ R := by
  apply h
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact ht

theorem mem_guard {b : RudExpr 1} {x : ZFSet.{u}} :
    x ∈ (ifEmpty (transViolations (.var 0)) b).run T ↔ T.IsTransitive ∧ x ∈ b.run T := by
  rw [run, mem_ifEmpty, eq_empty, no_transViolations_iff]
  rfl

structure Generates (l : List (RudExpr 2)) (e : RudExpr 1) : Prop where
  extensive (T : ZFSet.{u}) : T ⊆ e.run T
  values (T : ZFSet.{u}) (a : RudExpr 2) : a ∈ l →
    ∀ x ∈ T, ∀ y ∈ T, a.eval ![x, y] ∈ e.run T
  transitive (T : ZFSet.{u}) : T.IsTransitive → (e.run T).IsTransitive
  bounded (T : ZFSet.{u}) : T ∈ rudClosure T → e.run T ⊆ rudClosure T

private theorem step_single (a : RudExpr 2) :
    ∃ e : RudExpr 1, Generates.{u} [a] e := by
  obtain ⟨b, hb⟩ := exists_cover.{u} a
  obtain ⟨c, hc⟩ := exists_image.{u} a
  let e : RudExpr 1 := join (join (.var 0) c) (ifEmpty (transViolations (.var 0)) b)
  have he (T x : ZFSet.{u}) :
      x ∈ e.run T ↔ (x ∈ T ∨ x ∈ c.run T) ∨ T.IsTransitive ∧ x ∈ b.run T := by
    unfold e
    rw [run, eval_join, eval_join, mem_union, mem_union]
    exact or_congr Iff.rfl mem_guard
  refine ⟨e, fun T x hx => (he T x).mpr (.inl (.inl hx)), ?_, ?_, ?_⟩
  · intro T a' ha x hx y hy
    obtain rfl := List.mem_singleton.mp ha
    refine (he _ _).mpr (.inl (.inr ((hc _ _).mpr ⟨![x, y], ?_, rfl⟩)))
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i =>
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hy
  · intro T ht
    have h := hb T ht
    have eq : e.run T = b.run T := by
      ext x
      rw [he]
      constructor
      · rintro ((hx | hx) | ⟨_, hx⟩)
        · exact h.subset hx
        · obtain ⟨v, hv, rfl⟩ := (hc _ _).mp hx
          exact h.values v hv
        · exact hx
      · exact fun hx => .inr ⟨ht, hx⟩
    rw [eq]
    exact h.transitive
  · intro T ht x hx
    rcases (he T x).mp hx with (hx | hx) | ⟨hT, hx⟩
    · exact subset_rudClosure T hx
    · obtain ⟨v, hv, rfl⟩ := (hc _ _).mp hx
      exact rudClosed_rudClosure T a v fun i => subset_rudClosure T (hv i)
    · exact (rudClosure_transitive hT).mem_trans hx (run_mem (rudClosed_rudClosure T) ht)

theorem exists_step (l : List (RudExpr 2)) : ∃ e : RudExpr 1, Generates.{u} l e := by
  induction l with
  | nil =>
    refine ⟨.var 0, fun _ => le_rfl, ?_, fun _ h => h, fun T _ => subset_rudClosure T⟩
    intro _ _ ha
    exact (List.not_mem_nil ha).elim
  | cons a l ih =>
    obtain ⟨b, hb⟩ := step_single.{u} a
    obtain ⟨c, hc⟩ := ih
    have he (T : ZFSet.{u}) : (b.join c).run T = b.run T ∪ c.run T := eval_join _ _ _
    refine ⟨b.join c, ?_, ?_, ?_, ?_⟩
    · intro T x hx
      rw [he]
      exact mem_union.mpr (.inl (hb.extensive T hx))
    · intro T r hr x hx y hy
      rw [he, mem_union]
      rcases List.mem_cons.mp hr with rfl | hr
      · exact .inl (hb.values T r (by simp) x hx y hy)
      · exact .inr (hc.values T r hr x hx y hy)
    · intro T ht
      rw [he]
      exact (hb.transitive T ht).union (hc.transitive T ht)
    · intro T ht x hx
      rw [he, mem_union] at hx
      exact hx.elim (fun h => hb.bounded T ht h) (fun h => hc.bounded T ht h)

end RudExpr

noncomputable def basisStep : RudExpr 1 :=
  Classical.choose (RudExpr.exists_step.{u} FamilyBasis.basis)

private theorem basisStep_spec :
    RudExpr.Generates.{u} FamilyBasis.basis basisStep.{u} :=
  Classical.choose_spec (RudExpr.exists_step.{u} FamilyBasis.basis)

noncomputable def CPlusCode : RudExpr 1 :=
  basisStep.{u}.after (.join (.var 0) (.sing (.var 0)))

noncomputable def CPlus (U : ZFSet.{u}) : ZFSet.{u} := CPlusCode.{u}.run U

variable {U R x : ZFSet.{u}}

private theorem CPlus_eq (U : ZFSet.{u}) :
    CPlus U = basisStep.{u}.run (U ∪ {U}) := by
  rw [CPlus, CPlusCode, RudExpr.run, RudExpr.eval_after, RudExpr.eval_join, RudExpr.eval_sing]
  rfl

theorem CPlus_bounded_graph (β : Ordinal.{u}) :
    Bounded (@Mem β) (coords 2) (fun w => (w 0).val = CPlus (w 1).val) := by
  apply (CPlusCode.{u}.graph β).congr
  intro w
  rw [← Subtype.val_inj]
  change (w 0).val = CPlusCode.{u}.eval (fun i : Fin 1 => (w i.succ).val) ↔ _
  have he : (fun i : Fin 1 => (w i.succ).val) = ![(w 1).val] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [he]
  rfl

theorem adjoin_subset_CPlus (U : ZFSet.{u}) : U ∪ {U} ⊆ CPlus U := by
  rw [CPlus_eq]
  exact basisStep_spec.extensive _

theorem subset_CPlus (U : ZFSet.{u}) : U ⊆ CPlus U :=
  fun _ hx => adjoin_subset_CPlus U (mem_union.mpr (.inl hx))

theorem mem_CPlus (U : ZFSet.{u}) : U ∈ CPlus U :=
  adjoin_subset_CPlus U (mem_union.mpr (.inr (mem_singleton.mpr rfl)))

theorem CPlus_transitive (h : U.IsTransitive) : (CPlus U).IsTransitive := by
  rw [CPlus_eq]
  apply basisStep_spec.transitive
  intro y hy z hz
  apply mem_union.mpr
  left
  rcases mem_union.mp hy with hy | hy
  · exact h.mem_trans hz hy
  · rwa [mem_singleton.mp hy] at hz

theorem CPlus_mem (h : RudClosed R) (hu : U ∈ R) : CPlus U ∈ R :=
  RudExpr.run_mem (e := CPlusCode.{u}) h hu

theorem CPlus_subset (h : RudClosed R) (hu : U ∈ R) (hs : U ⊆ R) : CPlus U ⊆ R := by
  rw [CPlus_eq]
  have ht : U ∪ {U} ∈ rudClosure (U ∪ {U}) := by
    have hU := subset_rudClosure (U ∪ {U}) (mem_union.mpr (.inr (mem_singleton.mpr rfl)))
    have hR := rudClosed_rudClosure (U ∪ {U})
    exact hR.union hU (hR.singleton hU)
  have hsub : U ∪ {U} ⊆ R := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact hs hx
    · rwa [mem_singleton.mp hx]
  exact fun _ hx => rudClosure_minimal hsub h (basisStep_spec.bounded _ ht hx)

theorem basis_mem_CPlus (i : Fin 7) {x y : ZFSet.{u}} (hx : x ∈ U) (hy : y ∈ U) :
    (FamilyBasis.basisExpr i).eval ![x, y] ∈ CPlus U := by
  rw [CPlus_eq]
  exact basisStep_spec.values _ _ (List.get_mem FamilyBasis.basis i)
    x (mem_union.mpr (.inl hx)) y (mem_union.mpr (.inl hy))

theorem CPlus_iterate_mono (U : ZFSet.{u}) : Monotone fun n : ℕ => CPlus^[n] U := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact subset_CPlus _

theorem rudClosed_iUnion_CPlus (U : ZFSet.{u}) :
    RudClosed (⋃ n : ℕ, CPlus^[n] U) := by
  apply FamilyBasis.rudClosed_iff.mpr
  intro i x y hx hy
  obtain ⟨m, hm⟩ := mem_iUnion.mp hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hy
  refine mem_iUnion.mpr ⟨max m n + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact basis_mem_CPlus i (CPlus_iterate_mono U (le_max_left _ _) hm)
    (CPlus_iterate_mono U (le_max_right _ _) hn)

theorem CPlus_iterate_bound (U : ZFSet.{u}) (n : ℕ) :
    CPlus^[n] U ∈ rudClosure (U ∪ {U}) ∧ CPlus^[n] U ⊆ rudClosure (U ∪ {U}) := by
  induction n with
  | zero =>
    exact ⟨subset_rudClosure _ (mem_union.mpr (.inr (mem_singleton.mpr rfl))),
      fun _ hx => subset_rudClosure _ (mem_union.mpr (.inl hx))⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨CPlus_mem (rudClosed_rudClosure _) ih.1,
      CPlus_subset (rudClosed_rudClosure _) ih.1 ih.2⟩

theorem iUnion_CPlus (U : ZFSet.{u}) :
    (⋃ n : ℕ, CPlus^[n] U) = rudClosure (U ∪ {U}) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact (CPlus_iterate_bound U n).2 hn
  · exact rudClosure_minimal (fun _ hx => mem_iUnion.mpr ⟨1, adjoin_subset_CPlus U hx⟩)
      (rudClosed_iUnion_CPlus U)

theorem J_succ_eq_iUnion_CPlus (α : Ordinal.{u}) :
    J (α + 1) = ⋃ n : ℕ, CPlus^[n] (J α) := by
  rw [J_succ, iUnion_CPlus]

end

end OrdinalRecursion
