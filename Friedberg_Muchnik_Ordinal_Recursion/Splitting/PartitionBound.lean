module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RankedSlices
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.BoundedCodes

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Eval OrderType

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β)
  {X D : Obj β → Prop} {N U E F G : Obj β → Obj β → Prop} {j : Obj β → Obj β}
  {T k : Obj β}

namespace Matched

variable (l : CofBelow β)

include h l in
theorem Scan.short_of_listing (d : Scan N U) {R : Obj β → Obj β → Prop}
    (n : Native2 Mem R) (s : ∀ r x y, R r x → R r y → x = y) (c : Cut (projectum β) k)
    (cover : ∀ x, Mem x T → ∃ r, Mem r k ∧ R r x) : ShortSlices U T := by
  obtain ⟨μ, lt, rfl⟩ := (cut_iff h (projectum_le h) k).mp c
  obtain ⟨ν, ht, v, _, mc⟩ := l.unbounded_cardinals h lt
  refine ⟨point h mc.1, (cut_point h _).mpr ht, ?_⟩
  rintro ⟨t, A, Y, a, y, e⟩
  obtain ⟨I, f⟩ := inj_into h l mc.1 e
  let W := fun r u => Cut μ r ∧ Cut ν u ∧
    ∃ i x, Mem i Y ∧ RowAt I u i ∧ RowAt A i x ∧ R r x
  have m : Native2 Mem W := by
    have z := @Term.coord (Obj β) 2 0
    have u := @Term.coord (Obj β) 2 1
    have i := (Term.last (v := coords (α := Obj β) 2)).lift
    have p := SigmaOne.matrix (Bounded.mem (R := Mem) i (.param Y))
    have q := SigmaOne.matrix (Bounded.rowAt (.param I) u.lift.lift i)
    have b := (SigmaOne.matrix (.rowAt (.param A) i .last)).conj (n.apply z.lift.lift .last)
    exact (SigmaOne.matrix (Bounded.cut h (lt.trans_le (projectum_le h)).le z)).conj
      ((SigmaOne.matrix (Bounded.cut h mc.1.le u)).conj (p.conj (q.conj b)).ex.ex)
  refine mc.2 μ v (NativeTarget.internal_of_trace h (high_ordinal_trace h) ht lt
    (NativeTarget.of_listing h (uniformization h) mc.1.le (lt.trans_le (projectum_le h)).le m
      (fun _ _ b => b.1) ?_ ?_))
  · rintro r u w ⟨_, b, i, x, mi, f₁, q, p⟩ ⟨_, g, j, z, mj, f₂, q', p'⟩
    obtain rfl := s _ _ _ p p'
    exact (f.2 u b w g i mi j mj f₁ f₂).mpr
      ((d.names.inverse _).unique (d.label a q) (d.label a q'))
  · intro u b
    obtain ⟨i, mi, f₁⟩ := f.1 u b
    obtain ⟨x, mx, r⟩ := ((y _).mp mi).2
    obtain ⟨k, mk, p⟩ := cover x mx
    exact ⟨k, mk, b, i, x, mi, f₁, r, p⟩

theorem Data.short_slices (d : Data X j E F G) (a : Scan N U) (c : Cut (projectum β) k)
    (b : ∀ x, Mem x T → ∃ r, Mem r k ∧ Win h l.1 F G r (j x)) : ShortSlices U T := by
  let W := fun r x => ∃ y, j x = y ∧ Win h l.1 F G r y
  have n : Native2 Mem W :=
    ((d.graph.apply (Term.coord 1).lift .last).conj
      ((d.win_native h l.1).apply (Term.coord 0).lift .last)).ex
  apply a.short_of_listing h l n _ c
  · intro x m
    obtain ⟨r, t, p⟩ := b x m
    exact ⟨r, t, j x, rfl, p⟩
  · rintro r x y ⟨_, rfl, p⟩ ⟨_, rfl, q⟩
    exact d.injection (d.unique h l.1 p q)

end Matched

include h in
theorem partition_strict_cofinalities (l : CofBelow β) (wk : Weak Mem (diagonal h) D)
    (a : Native1 Mem X) : ∃ Y, Partition X Y ∧ ∀ i, Strong Mem (Y i) D := by
  obtain ⟨N, U, u⟩ := Matched.scan h l
  obtain ⟨j, E, F, G, d⟩ := Matched.data h a
  have p := d.partition h l.1
  exact ⟨_, p, fun i => Separate.strong (ops h)
    ⟨test_of_strict h wk (d.strict h l.1 i (u.strict h l (p.native i))
      (fun _ _ _ => d.short_slices h l u)), test_of_strict h wk (strict_negative (p.native i))⟩⟩

/-- Every β-r.e. set has a β-r.e. partition into two sets each strongly
reducible to any given weak oracle for the diagonal. -/
theorem partition_below_weak_oracle (wk : Weak Mem (diagonal h) D) (n : Native1 Mem X) :
    ∃ Y, Partition X Y ∧ ∀ i, Strong Mem (Y i) D := by
  rcases lt_or_ge (sigmaOneCof β) (projectum β) with low | high
  · rcases (projectumCof_le h).eq_or_lt with hd | hd
    · exact partition_regular_projectum h low hd wk n
    · exact partition_strict_cofinalities h ⟨low, hd⟩ wk n
  obtain ⟨Y, p, t⟩ := exists_tame_partition h high n
  refine ⟨Y, p, fun i => Separate.strong (ops h) ⟨?_, ?_⟩⟩
  · exact test_of_strict h wk (SigmaOne.strict (t i))
  · exact test_of_strict h wk (strict_negative (p.native i))

end OrdinalRecursion.Splitting
