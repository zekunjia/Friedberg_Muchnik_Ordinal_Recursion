module

public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.Products
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Lengths
public import Friedberg_Muchnik_Ordinal_Recursion.Outer.Club

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet

universe u

variable {β μ : Ordinal.{u}} {f g : Ordinal.{u} → Ordinal.{u}}

theorem variable_height (h : IsSuccLimit β) (l : CofBelow β) (s : kappa β < theta β)
    (v : projectumCof β < theta β) : kappa β = projectumCof β := by
  obtain ⟨f, g, c⟩ := crossings h l
  let z := Crossings.first β f g
  have m := c.first_map h
  have n : NativeMap β (kappa β) (projectumCof β) z := by
    refine ⟨m.dom, m.cod, m.maps, .matrix ?_⟩
    refine (m.strict.bounded_binary h l s v (.coord 0) (.coord 1)).congr ?_
    intro w
    exact ⟨fun t => t.2.2, fun t => by
      obtain ⟨i, hi, x, y⟩ := t
      exact ⟨mem_toZFSet_iff.mpr ⟨i, hi, x⟩, mem_toZFSet_iff.mpr ⟨_, m.maps i hi, y⟩, i, hi, x, y⟩⟩
  refine le_antisymm (kappa_le h) (recCof_min ⟨(kappa_spec h).1, g ∘ z, c.lower.comp h n, ?_⟩)
  intro j hj
  obtain ⟨i, hi, t⟩ := c.upper.cof _ hj
  exact ⟨i, hi, t.trans (c.at_first h hi).2.le⟩

theorem successor_ne_projectumCof (h : IsSuccLimit β) (l : CofBelow β) (s : kappa β < theta β)
    (a : SuccessorData β (theta β) μ) : theta β ≠ projectumCof β := by
  intro eq
  obtain ⟨f, g, c⟩ := crossings h l
  have u := c.increasing h
  obtain ⟨r, hr, t⟩ := strict_bounded_successor h l a s u.graph.strict
    (fun _ _ _ => Graph.right_unique)
  obtain ⟨i, hi, ge⟩ := u.cof r (hr.trans_eq eq)
  have m := u.graph.maps i hi
  have b := t (point h (hi.trans_le u.graph.dom)) (point h (m.trans_le u.graph.cod))
    ((cut_point h _).mpr hi) ((cut_point h _).mpr (m.trans_eq eq.symm)) ⟨i, hi, rfl, rfl⟩
  exact ((cut_point h _).mp b).not_ge ge

theorem successor_ne_projectum (h : IsSuccLimit β) (l : CofBelow β)
    (a : SuccessorData β (theta β) μ) : theta β ≠ projectum β := by
  intro eq
  obtain ⟨τ, m, t, w, c⟩ := l.unbounded_cardinals h (a.smaller.trans_eq eq)
  exact t.not_ge (a.greatest τ (m.trans_eq eq.symm) w c)

structure Bounds (β : Ordinal.{u}) (u f : Ordinal.{u} → Ordinal.{u}) : Prop where
  cert : Increasing β (kappa β) (projectum β) f
  graph : StrictMap β (kappa β) (projectum β) u
  le : ∀ i < kappa β, u i ≤ theta β
  mono : MonotoneOn u (Set.Iio (kappa β))
  cofinal : ∀ j < theta β, ∃ i < kappa β, j < u i
  full : ∀ {μ}, SuccessorData β (theta β) μ → ∀ i < kappa β, u i = theta β
  fixed : theta β ≤ projectumCof β → ∀ i < kappa β, u i < projectumCof β

theorem bounds (h : IsSuccLimit β) (l : CofBelow β) (s : kappa β < theta β) :
    ∃ u f, Bounds β u f := by
  obtain ⟨f, g, c⟩ := crossings h l
  have p := theta_le h (names h)
  by_cases d' : theta β = projectumCof β
  · have t := c.increasing h
    refine ⟨_, f, c.upper, ⟨t.graph.dom, projectum_le h,
      fun i hi => (t.graph.maps i hi).trans l.2, t.graph.strict⟩,
      fun i hi => (t.graph.maps i hi).le.trans_eq d'.symm, t.mono, ?_,
      fun a => ((successor_ne_projectumCof h l s a) d').elim, fun _ => t.graph.maps⟩
    intro j hj
    obtain ⟨i, hi, r⟩ := t.cof _ ((projectumCof_limit h).succ_lt (hj.trans_eq d'))
    exact ⟨i, hi, succ_le_iff.mp r⟩
  by_cases e : theta β = projectum β
  · have t := c.upper
    refine ⟨f, f, t, t.graph, fun i hi => (t.graph.maps i hi).le.trans_eq e.symm, t.mono, ?_,
      fun a => ((successor_ne_projectum h l a) e).elim,
      fun q => (l.2.not_ge (e.symm.le.trans q)).elim⟩
    intro j hj
    obtain ⟨i, hi, r⟩ := t.cof _ ((projectum_limit h).succ_lt (hj.trans_eq e))
    exact ⟨i, hi, succ_le_iff.mp r⟩
  have lt := p.lt_of_ne e
  have u : StrictMap β (kappa β) (projectum β) (fun _ => theta β) := by
    have m := c.upper.graph
    refine ⟨m.dom, m.cod, fun _ _ => lt, SigmaOne.strict (.matrix ?_)⟩
    have r := Bounded.cut h m.dom (@Term.coord (Obj β) 2 0)
    refine (r.conj (.eq (.coord 1) (.param (point h (lt.trans_le m.cod))))).congr ?_
    intro w
    constructor
    · rintro ⟨hx, hy⟩
      obtain ⟨i, hi, e⟩ := mem_toZFSet_iff.mp hx
      exact ⟨i, hi, e, congrArg Subtype.val hy.symm⟩
    · rintro ⟨i, hi, t, w⟩
      exact ⟨mem_toZFSet_iff.mpr ⟨i, hi, t⟩, Subtype.ext w.symm⟩
  exact ⟨_, f, c.upper, u, fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl,
    fun _ t => ⟨0, (kappa_limit h).pos, t⟩, fun _ _ _ => rfl, fun q _ _ => q.lt_of_ne d'⟩

end
end OrdinalRecursion.Long
