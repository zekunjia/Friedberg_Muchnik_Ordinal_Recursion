module

public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.Second
public import Friedberg_Muchnik_Ordinal_Recursion.High.Trace
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.Exhaustion

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet

universe u
variable {β δ : Ordinal.{u}} {E : Obj β → Obj β → Prop}

theorem high_collection (h : IsSuccLimit β) (hc : projectum β ≤ sigmaOneCof β)
    (hd : δ < projectum β) (n : Native2 Mem E) :
    ∃ B : Obj β, ∀ x, Cut δ x → (∃ y, E x y) → ∃ y, Mem y B ∧ E x y := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have d : Native1 Mem (fun x => ∃ y, E x y) := (n.apply (Term.coord 0).lift .last).ex
  obtain ⟨D, g⟩ := high_ordinal_trace h hd d
  let F := fun x y => E x y ∨ ¬ Mem x D
  have e : Native2 Mem F := SigmaOne.disj n (.matrix (.neg (.mem (.coord 0) (.param D))))
  have t (x : Obj β) (hx : Cut δ x) : ∃ y, F x y := by
    by_cases m : Mem x D
    · obtain ⟨y, hy⟩ := ((g x).2 m).2
      exact ⟨y, .inl hy⟩
    · exact ⟨(ops h).empty, .inr m⟩
  obtain ⟨B, b⟩ := proper_native_collection h (hd.trans_le hc) e t
  refine ⟨B, fun x hx a => ?_⟩
  obtain ⟨y, hy, k⟩ := b x hx
  exact ⟨y, hy, k.resolve_right (not_not.mpr ((g x).1 ⟨hx, a⟩))⟩

theorem high_partial_bound (h : IsSuccLimit β) (hc : projectum β ≤ sigmaOneCof β)
    (hd : δ < projectum β) (n : Native2 Mem E)
    (single : ∀ x y z, Cut δ x → Cut (sigmaOneCof β) y → Cut (sigmaOneCof β) z →
      E x y → E x z → y = z) :
    ∃ a < sigmaOneCof β, ∀ x y, Cut δ x → Cut (sigmaOneCof β) y → E x y → Cut a y := by
  obtain ⟨V, v⟩ := native_exhaustion h
  let F := fun x L => ∃ t, E x t ∧ V t L
  have e : Native2 Mem F := by
    have a := @Term.coord (Obj β) 2
    exact ((n.apply (a 0).lift .last).conj (v.native.apply .last (a 1).lift)).ex
  obtain ⟨B, b⟩ := high_collection h hc hd e
  obtain ⟨i, U, u, m⟩ := v.covers B
  obtain ⟨a, ha, rfl⟩ := (cut_iff h (sigmaOneCof_le h) i).1 (v.domain _ _ u)
  refine ⟨a, ha, fun x y hx hy t => ?_⟩
  obtain ⟨L, l, _⟩ := v.total y hy
  obtain ⟨Z, z, j, g, w⟩ := b x hx ⟨L, y, t, l⟩
  have eq := single x j y hx (v.domain _ _ w) hy g t
  subst j
  obtain ⟨r, hr, rfl⟩ := (cut_iff h (sigmaOneCof_le h) y).1 hy
  apply (cut_point h _).2
  have eZ : Z.val ∈ U.val := (v.transitive _ _ u).mem_trans z m
  by_contra bad
  rcases (le_of_not_gt bad).eq_or_lt with e | e
  · subst r
    have t' := (v.total _ (v.domain _ _ u)).unique w u
    subst Z
    exact (lt_irrefl _) (rank_lt_of_mem eZ)
  · exact (lt_irrefl _) (rank_lt_of_mem
      (v.increasing _ _ _ _ u w ((point_mem h _ _).2 e) eZ))

theorem StrictMap.bounded_sigmaOneCof (h : IsSuccLimit β) (hc : projectum β ≤ sigmaOneCof β)
    {f : Ordinal.{u} → Ordinal.{u}} (a : StrictMap β δ (sigmaOneCof β) f)
    (hd : δ < kappa β) : ∃ j < sigmaOneCof β, ∀ i < δ, f i < j := by
  obtain ⟨g, ng, inj⟩ := projectum_spec h
  have u := ng.restrict h (sigmaOneCof_le h)
  obtain ⟨b, hb, gbd⟩ := (u.toStrict.comp h a).bounded h hd
  let E := fun x y : Obj β => Graph (sigmaOneCof β) g y x
  have n : Native2 Mem E := u.native.apply (.coord 1) (.coord 0)
  have single (x y z : Obj β) (_ : Cut b x) (_ : Cut (sigmaOneCof β) y) (_ : Cut (sigmaOneCof β) z)
      (t : E x y) (v : E x z) : y = z := by
    obtain ⟨i, hi, eq, t⟩ := t
    obtain ⟨j, hj, e, v⟩ := v
    obtain rfl := inj (hi.trans_le (sigmaOneCof_le h)) (hj.trans_le (sigmaOneCof_le h))
      (toZFSet_injective (t.trans v.symm))
    exact Subtype.ext (eq.symm.trans e)
  obtain ⟨j, hj, bd⟩ := high_partial_bound h hc hb n single
  refine ⟨j, hj, fun i hi => ?_⟩
  have l := a.maps i hi
  exact (cut_point h (l.trans_le (sigmaOneCof_le h))).1
    (bd (point h ((gbd i hi).trans (hb.trans_le (projectum_le h)))) _
      ((cut_point h _).2 (gbd i hi)) ((cut_point h _).2 l) ⟨f i, l, rfl, rfl⟩)

end OrdinalRecursion

end
