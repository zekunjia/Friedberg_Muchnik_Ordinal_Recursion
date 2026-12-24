module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanEnumeration
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.StrictRaised

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β γ δ : Ordinal.{u}}

theorem theta_eq : theta height.{u} = alpha := by
  refine le_antisymm ((theta_le limit (names limit)).trans_eq projectum_eq) (le_of_not_gt ?_)
  intro t
  have h := isSuccLimit_add height.{u} isSuccLimit_omega0
  have b : height.{u} < height + ω := lt_add_of_pos_right _ omega0_pos
  have d := (theta_spec limit (names limit)).internal_target h limit b
  exact (alpha_card _ h (proper.trans b)).2 _ t (d.restrict h proper.le)

theorem omegaOne_regular (h : IsSuccLimit β) (b : alpha ≤ β) : NativeRegular β omegaOne := by
  apply NativeRegular.of_le_recCof
  by_contra! d
  have l := one_lt_alpha.trans_le b
  have m := omega_lt_one.trans l
  have p := small_below h l.le omega_lt_one le_rfl (fun _ => greatest_countable h b)
  obtain ⟨_, f, n, c⟩ := recCof_spec h l.le
  obtain ⟨g, ng, inj⟩ := NativeTarget.of_cofinal h (uniformization h) omegaOne_limit m
    (Pairing.squareClosed_cardinal h (AlephOmega.omega_card _ h m) le_rfl) p d n c
  have u := isSuccLimit_add β isSuccLimit_omega0
  have r : β < β + ω := lt_add_of_pos_right _ omega0_pos
  exact ((alephL_mem 1).2 _ u (l.trans r)).2 _ omega_lt_one
    ⟨g, AlephOmega.raised_internal u h r ng, inj⟩

theorem bounded_map (h : IsSuccLimit β) (b : alpha < β) (d : δ < omegaOne)
    {f : Ordinal.{u} → Ordinal.{u}} (m : InternalMap β δ alpha f) :
    ∃ j < omegaOne, ∀ i < δ, f i < alephL j := by
  let R := fun x y : Obj β => ∃ z a, Graph δ f x z ∧ Graph omegaOne alephL y a ∧ Mem z a
  have e := enumeration h b
  have r : Native2 Mem R := by
    have z := Term.last (v := coords (α := Obj β) 2)
    have g := m.bounded (Term.coord 0).lift.lift z.lift
    have t := e.bounded (Term.coord (1 : Fin 2)).lift.lift .last
    exact (SigmaOne.matrix (g.conj (t.conj (.mem z.lift .last)))).ex.ex
  obtain ⟨Q, n, s, u⟩ := uniformization h R r
  have dom (x y) (q : Q x y) : Cut δ x := by
    obtain ⟨_, _, ⟨i, hi, eq, _⟩, _⟩ := s _ _ q
    exact mem_toZFSet_iff.mpr ⟨_, hi, eq⟩
  have cod (x y) (q : Q x y) : Cut omegaOne y := by
    obtain ⟨_, _, _, ⟨i, hi, eq, _⟩, _⟩ := s _ _ q
    exact mem_toZFSet_iff.mpr ⟨_, hi, eq⟩
  have total : TotalOn δ Q := by
    intro x hx
    obtain ⟨i, hi, eq⟩ := mem_toZFSet_iff.mp hx
    obtain ⟨j, hj, lt⟩ := cofinal (m.maps i hi)
    exact u x ⟨point h (hj.trans e.dom), point h ((m.maps i hi).trans b),
      point h ((alephL_lt.mpr hj).trans b), ⟨i, hi, eq, rfl⟩, ⟨j, hj, rfl, rfl⟩,
      (point_mem h _ _).mpr lt⟩
  obtain ⟨g, maps, rfl⟩ := graph_of_total h m.dom.le e.dom.le dom cod total
  obtain ⟨j, hj, v⟩ := omegaOne_regular h b.le _ d g ⟨m.dom.le, e.dom.le, maps, n⟩
  refine ⟨j, hj, ?_⟩
  intro i hi
  obtain ⟨z, a, p, q, t⟩ := s (point h (hi.trans m.dom))
    (point h ((maps i hi).trans e.dom)) ⟨i, hi, rfl, rfl⟩
  obtain rfl := Graph.right_unique p (show Graph δ f _ (point h ((m.maps i hi).trans b))
    from ⟨i, hi, rfl, rfl⟩)
  obtain rfl := Graph.right_unique q (show Graph omegaOne alephL _
    (point h ((alephL_lt.mpr (maps i hi)).trans b)) from ⟨g i, maps i hi, rfl, rfl⟩)
  exact ((point_mem h _ _).mp t).trans (alephL_mono (v _ hi))

theorem strict_cofinal_bound (h : IsSuccLimit β) (b : alpha ≤ β)
    {f : Ordinal.{u} → Ordinal.{u}} (d : δ ≤ β) (m : ∀ i < δ, f i < alpha)
    (n : StrictGraph (@Mem β) (Graph δ f)) (c : ∀ j < alpha, ∃ i < δ, j ≤ f i) :
    omegaOne ≤ δ := by
  apply le_of_not_gt
  intro lo
  have l := isSuccLimit_add β isSuccLimit_omega0
  have r : β < β + ω := lt_add_of_pos_right _ omega0_pos
  obtain ⟨j, hj, v⟩ := bounded_map l (b.trans_lt r) lo (n.internal_map l h r d b m)
  obtain ⟨i, hi, t⟩ := c _ (alephL_lt.mpr hj)
  exact (v _ hi).not_ge t

theorem kappa_eq : kappa height.{u} = omegaOne := by
  refine le_antisymm ((kappa_le limit).trans projectumCof_le) ?_
  obtain ⟨b, f, m, c, n⟩ := kappa_spec limit.{u}
  rw [projectum_eq] at b m c
  exact strict_cofinal_bound limit proper.le (b.trans proper.le) m n c

theorem projectumCof_eq : projectumCof height.{u} = omegaOne :=
  le_antisymm projectumCof_le (kappa_eq ▸ kappa_le limit)

end
end OrdinalRecursion.Splitting.Friedman
