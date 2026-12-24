module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.MatchedSupports
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ShortTrace

@[expose] public section

namespace OrdinalRecursion.Splitting.Matched

open Ordinal Order Eval Names

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  {X A D : Obj β → Prop} {E F G N : Obj β → Obj β → Prop} {j : Obj β → Obj β}
  {T k : Obj β}

def Beyond (N : Obj β → Obj β → Prop) (P B : Obj β) :=
  ∃ x y, Mem x P ∧ N y x ∧ ¬ Mem y B

def BoundedCodes (N : Obj β → Obj β → Prop) (P : Obj β) :=
  ∃ B, Cut (projectum β) B ∧ ¬ Beyond N P B

include h l in
theorem strict_boundedCodes (n : Presentation N) (a : Native1 Mem A) :
    StrictPredicate Mem (fun P => BoundedCodes N P ∧ positive A P) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let R := fun P k => ∃ x, N k x ∧ (¬ Mem x P ∨ A x)
  have nr : Native2 Mem R :=
    ((n.native.apply (Term.coord 1).lift .last).conj
      ((SigmaOne.matrix (.neg (.mem .last (Term.coord 0).lift))).disj (a.apply .last))).ex
  have b : Native2 Mem (Beyond N) := by
    have x := (Term.last (v := coords (α := Obj β) 2)).lift
    exact ((SigmaOne.matrix (.mem x (Term.coord 0).lift.lift)).conj
      ((n.native.apply .last x).conj (.matrix (.neg (.mem .last (Term.coord 1).lift.lift))))).ex.ex
  have P := (@Term.coord (Obj β) 1 0).lift
  have B := Term.last (v := coords (α := Obj β) 1)
  have u := (SigmaOne.matrix (Bounded.cut h (projectum_le h) B)).strict
  have v := SigmaTwo.rejection (b.apply P B)
  apply (u.conj (v.conj ((strict_small_rows h l nr).apply P B))).ex.congr
  intro w
  constructor
  · rintro ⟨B, c, t, _, p⟩
    refine ⟨⟨B, c, t⟩, fun x m => ?_⟩
    obtain ⟨k, y⟩ := n.list.onto x
    have z : Mem k B := Classical.byContradiction (fun no => t ⟨x, k, m, y, no⟩)
    obtain ⟨r, g, f⟩ := p k z
    obtain rfl := n.list.single k r x g y
    exact f.resolve_left (not_not.mpr m)
  · rintro ⟨⟨B, c, t⟩, p⟩
    obtain ⟨μ, lt, rfl⟩ := (cut_iff h (projectum_le h) B).mp c
    have ub := lt.trans_le (projectum_le h)
    obtain ⟨I, g⟩ := (InternalTarget.refl h ub).table h ub ub
    refine ⟨_, c, t, ⟨_, I, c, g⟩, fun k m => ?_⟩
    obtain ⟨x, y, _⟩ := n.total k (c.of_mem m)
    exact ⟨x, y, or_iff_not_imp_left.mpr fun v => p x (not_not.mp v)⟩

theorem Data.codes_bound (d : Data X j E F G) (hd : projectumCof β = projectum β)
    (n : Presentation N) (c : Cut (projectum β) k)
    (b : ∀ x, Mem x T → ∃ r, Mem r k ∧ Win h l F G r (j x)) : BoundedCodes N T := by
  obtain ⟨μ, lt, rfl⟩ := (cut_iff h (projectum_le h) k).mp c
  let R := fun r a => ∃ x y, N a x ∧ j x = y ∧ Win h l F G r y
  have nr : Native2 Mem R := by
    have t (i : Fin 2) := (@Term.coord (Obj β) 2 i).lift.lift
    have x := (Term.last (v := coords (α := Obj β) 2)).lift
    exact ((n.native.apply (t 1) x).conj ((d.graph.apply x .last).conj
      ((d.win_native h l).apply (t 0) .last))).ex.ex
  have one (r a z) (u : R r a) (v : R r z) : a = z := by
    obtain ⟨x, _, f, rfl, m⟩ := u
    obtain ⟨y, _, g, rfl, p⟩ := v
    obtain rfl := d.injection (d.unique h l m p)
    exact (n.inverse _).unique f g
  obtain ⟨ν, v, bound⟩ := regular_partial_bound h hd lt nr (fun _ _ _ _ _ _ => one _ _ _)
  refine ⟨point h (v.trans_le (projectum_le h)), (cut_point h _).mpr v, ?_⟩
  rintro ⟨x, y, z, e, no⟩
  obtain ⟨r, mr, f⟩ := b x z
  exact no (bound r y mr (n.list.domain _ _ e) ⟨x, j x, e, rfl, f⟩)

end OrdinalRecursion.Splitting.Matched

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}} {X D : Obj β → Prop}

/-- When cf_Σ₁(β) < β∗ and cf_Σ₁^β(β∗) = β∗, every β-r.e. set has a
β-r.e. partition into pieces strongly reducible to any weak oracle for
the diagonal. -/
theorem partition_regular_projectum (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (hd : projectumCof β = projectum β) (wk : Weak Mem (diagonal h) D)
    (a : Native1 Mem X) : ∃ Y, Partition X Y ∧ ∀ i, Strong Mem (Y i) D := by
  obtain ⟨N, n⟩ := presentation h l.le
  obtain ⟨j, E, F, G, d⟩ := Matched.data h a
  have p := d.partition h l
  exact ⟨_, p, fun i => Separate.strong (ops h)
    ⟨test_of_strict h wk (d.strict h l i (Matched.strict_boundedCodes h l n (p.native i))
      (fun _ _ _ => d.codes_bound h l hd n)), test_of_strict h wk (strict_negative (p.native i))⟩⟩

end OrdinalRecursion.Splitting
