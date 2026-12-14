module

public import Friedberg_Muchnik_Ordinal_Recursion.Display.Cutoffs

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet

universe u

variable {β : Ordinal.{u}} {f g : Ordinal.{u} → Ordinal.{u}}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}

structure Increasing (β δ ρ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) : Prop where
  graph : StrictMap β δ ρ f
  mono : MonotoneOn f (Set.Iio δ)
  cof : ∀ t < ρ, ∃ i < δ, t ≤ f i

structure Crossings (β : Ordinal.{u}) (f g : Ordinal.{u} → Ordinal.{u}) : Prop where
  upper : Increasing β (kappa β) (projectum β) f
  lower : NativeMap β (projectumCof β) (projectum β) g
  cof : ∀ t < projectum β, ∃ i < projectumCof β, t ≤ g i

theorem crossings (h : IsSuccLimit β) (l : CofBelow β) : ∃ f g, Crossings β f g := by
  obtain ⟨f, t, m, c⟩ := increasing_cofinal h l
  obtain ⟨_, g, n, e⟩ := recCof_spec h (projectum_le h)
  exact ⟨f, g, ⟨t, m, c⟩, n, e⟩

def Exceeds (g : Ordinal.{u} → Ordinal.{u}) (x v : Obj β) : Prop :=
  ∃ y, Graph (projectumCof β) g v y ∧ Mem x y

theorem exceeds_native (ng : NativeMap β (projectumCof β) (projectum β) g)
    {x t : Γ → Obj β} (hx : Term v x) (ht : Term v t) :
    SigmaOne Mem v (fun w => Exceeds g (x w) (t w)) :=
  ((ng.native.apply ht.lift .last).conj (.matrix (.mem hx.lift .last))).ex

theorem exceeds_iff (h : IsSuccLimit β) (ng : NativeMap β (projectumCof β) (projectum β) g)
    {a : Ordinal.{u}} (ha : a < β) (v : Obj β) :
    Exceeds g (point h ha) v ↔ ∃ j, ∃ t : j < projectumCof β,
      v = point h (t.trans_le ng.dom) ∧ a < g j := by
  constructor
  · rintro ⟨y, ⟨j, t, e, u⟩, r⟩
    refine ⟨j, t, Subtype.ext e.symm, toZFSet_mem_toZFSet_iff.mp ?_⟩
    rw [u]
    exact r
  · rintro ⟨j, t, rfl, r⟩
    exact ⟨point h ((ng.maps _ t).trans_le ng.cod), ⟨j, t, rfl, rfl⟩,
      toZFSet_mem_toZFSet_iff.mpr r⟩

namespace Crossings

noncomputable def first (β : Ordinal.{u}) (f g : Ordinal.{u} → Ordinal.{u})
    (i : Ordinal.{u}) : Ordinal.{u} := sInf {j | j < projectumCof β ∧ f i < g j}

variable (h : IsSuccLimit β) (c : Crossings β f g)

include h c in
theorem at_first {i : Ordinal.{u}} (hi : i < kappa β) :
    first β f g i < projectumCof β ∧ f i < g (first β f g i) := by
  obtain ⟨j, t, u⟩ := c.cof _ ((projectum_limit h).succ_lt (c.upper.graph.maps _ hi))
  exact csInf_mem (s := {j | j < projectumCof β ∧ f i < g j}) ⟨j, t, succ_le_iff.mp u⟩

theorem first_le {i j : Ordinal.{u}} (hj : j < projectumCof β) (p : f i < g j) :
    first β f g i ≤ j :=
  csInf_le (s := {j | j < projectumCof β ∧ f i < g j}) ⟨0, fun _ _ => zero_le⟩ ⟨hj, p⟩

include h c in
theorem first_map : StrictMap β (kappa β) (projectumCof β) (first β f g) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  refine ⟨c.upper.graph.dom, c.lower.dom, fun _ t => (c.at_first h t).1, ?_⟩
  have t := @Term.coord (Obj β) 2
  have a := Term.last (v := coords (α := Obj β) 2)
  have lt := exceeds_native c.lower a (t 1).lift
  have earlier := ((SigmaOne.matrix (.mem Term.last (t 1).lift.lift)).conj
    (exceeds_native c.lower a.lift .last)).ex
  have w := (c.upper.graph.strict.apply (t 0).lift a).conj (lt.strict.conj (.rejection earlier))
  refine w.ex.congr ?_
  intro z
  constructor
  · rintro ⟨x, ⟨i, hi, e, u⟩, p, no⟩
    have hf := (c.upper.graph.maps i hi).trans_le c.upper.graph.cod
    have ex : x = point h hf := Subtype.ext u.symm
    subst x
    obtain ⟨j, hj, eq, q⟩ := (exceeds_iff h c.lower hf _).mp p
    have le := first_le (f := f) hj q
    have he : first β f g i = j := le.eq_of_not_lt fun lt => by
      have sm := c.at_first h hi
      refine no ⟨point h (sm.1.trans_le c.lower.dom), ?_, (exceeds_iff h c.lower hf _).mpr
        ⟨_, sm.1, rfl, sm.2⟩⟩
      rw [eq]
      exact (point_mem h (sm.1.trans_le c.lower.dom) (hj.trans_le c.lower.dom)).mpr lt
    exact ⟨i, hi, e, (congrArg Ordinal.toZFSet he).trans (congrArg Subtype.val eq.symm)⟩
  · rintro ⟨i, hi, e, u⟩
    have hf := (c.upper.graph.maps i hi).trans_le c.upper.graph.cod
    have sm := c.at_first h hi
    refine ⟨point h hf, ⟨i, hi, e, rfl⟩, (exceeds_iff h c.lower hf _).mpr
      ⟨_, sm.1, Subtype.ext u.symm, sm.2⟩, ?_⟩
    rintro ⟨v, m, p⟩
    obtain ⟨j, hj, rfl, q⟩ := (exceeds_iff h c.lower hf _).mp p
    have r : j.toZFSet ∈ (first β f g i).toZFSet := by rw [u]; exact m
    exact (toZFSet_mem_toZFSet_iff.mp r).not_ge (first_le hj q)

include h c in
theorem increasing : Increasing β (kappa β) (projectumCof β) (first β f g) := by
  refine ⟨c.first_map h, ?_, ?_⟩
  · intro i hi j hj ij
    have sm := c.at_first h hj
    exact first_le sm.1 ((c.upper.mono hi hj ij).trans_lt sm.2)
  · intro j hj
    have bound : ∃ t < projectum β, ∀ k < j, g k < t := by
      by_contra! r
      exact hj.not_ge (recCof_min ⟨hj.le.trans (projectumCof_le h), g, c.lower.restrict h hj.le, r⟩)
    obtain ⟨t, ht, gt⟩ := bound
    obtain ⟨i, hi, le⟩ := c.upper.cof t ht
    exact ⟨i, hi, le_of_not_gt fun u => (gt _ u).not_ge (le.trans (c.at_first h hi).2.le)⟩

end Crossings

end
end OrdinalRecursion.Long
