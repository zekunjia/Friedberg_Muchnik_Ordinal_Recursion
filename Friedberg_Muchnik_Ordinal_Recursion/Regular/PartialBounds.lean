module

public import Friedberg_Muchnik_Ordinal_Recursion.High.Trace
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.ShortOrdinal

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet

universe u

variable {β δ : Ordinal.{u}} {E : Obj β → Obj β → Prop}

theorem regular_partial_bound (h : IsSuccLimit β) (hd : projectumCof β = projectum β)
    (ht : δ < projectum β) (n : Native2 Mem E)
    (single : ∀ x y z, Cut δ x → Cut (projectum β) y → Cut (projectum β) z →
      E x y → E x z → y = z) :
    ∃ a < projectum β, ∀ x y, Cut δ x → Cut (projectum β) y → E x y → Cut a y := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let p := projectum β
  let z := point h h.pos
  have zc : Cut p z := (cut_point h _).2 (projectum_limit h).pos
  have dx := ht.le.trans (projectum_le h)
  let R := fun x y : Obj β => Cut p y ∧ E x y
  have r : Native2 Mem R := (SigmaOne.matrix (Bounded.cut h (projectum_le h) (.coord 1))).conj n
  have ex : Native1 Mem (fun x => ∃ y, R x y) := (r.apply (Term.coord 0).lift .last).ex
  obtain ⟨D, q⟩ := high_ordinal_trace h ht ex
  let F := fun x y => Cut δ x ∧ (R x y ∨ ¬ Mem x D ∧ y = z)
  have nf : Native2 Mem F :=
    (SigmaOne.matrix (Bounded.cut h dx (.coord 0))).conj
      (SigmaOne.disj r (.matrix (.conj (.neg (.mem (.coord 0) (.param D)))
        (.eq (.coord 1) (.param z)))))
  have range (x y) (e : F x y) : Cut p y :=
    e.2.elim And.left (fun v => v.2.symm ▸ zc)
  have total : TotalOn δ F := by
    intro x hx
    by_cases k : Mem x D
    · obtain ⟨y, hy⟩ := ((q x).2 k).2
      refine ⟨y, ⟨hx, .inl hy⟩, fun w hw => ?_⟩
      have a := hw.2.resolve_right fun t => t.1 k
      exact single _ _ _ hx a.1 hy.1 a.2 hy.2
    · refine ⟨z, ⟨hx, .inr ⟨k, rfl⟩⟩, fun w hw => ?_⟩
      exact (hw.2.resolve_left fun t => k ((q x).1 ⟨hx, w, t⟩)).2
  obtain ⟨f, m, g⟩ := graph_of_total h dx (projectum_le h) (fun _ _ t => t.1) range total
  have nm : NativeMap β δ p f := ⟨dx, projectum_le h, m, g ▸ nf⟩
  obtain ⟨a, ha, b⟩ := NativeRegular.of_le_recCof (β := β) (ρ := p) hd.ge δ ht f nm
  refine ⟨a, ha, fun x y hx hy u => ?_⟩
  have t : F x y := ⟨hx, .inl ⟨hy, u⟩⟩
  rw [g] at t
  obtain ⟨i, hi, _, e⟩ := t
  exact mem_toZFSet_iff.2 ⟨_, b i hi, e⟩

theorem regular_proper (h : IsSuccLimit β) (hc : sigmaOneCof β < projectum β)
    (hd : projectumCof β = projectum β) : projectum β < β := by
  apply (projectum_le h).lt_of_ne
  intro eq
  have a : projectumCof β = sigmaOneCof β := by rw [projectumCof, eq]
  exact hc.ne (a.symm.trans hd)

end OrdinalRecursion

end
