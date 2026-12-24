module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanCalibration
public import Friedberg_Muchnik_Ordinal_Recursion.Names.Presentation

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β δ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}

def CofinalInL (δ μ : Ordinal.{u}) : Prop :=
  ∃ β, IsSuccLimit β ∧ ∃ f, InternalMap β δ μ f ∧ ∀ j < μ, ∃ i < δ, j ≤ f i

/-- The cofinality of α computed using constructible maps is the first uncountable
ordinal of L. The ambient cofinality is not assumed to agree. -/
theorem cofinality_in_L : IsLeast {δ | CofinalInL δ alpha.{u}} omegaOne := by
  refine ⟨⟨height, limit, _, enumeration limit proper, ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨i, hi, e⟩ := cofinal hj
    exact ⟨i, hi, e.le⟩
  · rintro δ ⟨β, h, f, m, c⟩
    exact strict_cofinal_bound h m.cod.le m.dom.le m.maps m.native.native.strict c

theorem short_map (h : IsSuccLimit β) (d : δ < omegaOne) (m : InternalMap β δ alpha f) :
    InternalMap height δ alpha f := by
  obtain ⟨j, hj, bound⟩ := bounded_map h m.cod d m
  obtain ⟨G, g⟩ := m.graph
  have l := max_lt (alephL_lt.mpr hj) (d.trans one_lt_alpha)
  have small := small_graph l (le_max_right _ _) (fun i hi => (bound i hi).trans_le
    (le_max_left _ _)) (G := G) (f := f) g
  exact ⟨d.trans (one_lt_alpha.trans proper), proper, m.maps, ⟨G.val, S_mono proper.le small⟩, g⟩

theorem short_sequence (h : IsSuccLimit β) (b : height < β) (d : δ < omegaOne)
    {R : Obj height.{u} → Obj height → Prop} (t : TotalOn δ R)
    (n : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y : Γ → Obj β}, Term v x → Term v y →
      Bounded Mem v (fun w => Raised R (x w) (y w))) :
    Native2 Mem (fun x y => Cut δ x ∧ R x y) := by
  obtain ⟨E, e⟩ := presentation limit.{u} cof_below.1.le
  let Q := fun x k => Cut δ x ∧ ∃ y, R x y ∧ E k y
  have lt := d.trans (one_lt_alpha.trans proper)
  have cod : ∀ x k, Q x k → Cut alpha k := by
    rintro _ _ ⟨_, y, _, a⟩
    exact projectum_eq ▸ e.list.domain _ _ a
  have total : TotalOn δ Q := by
    intro x hx
    obtain ⟨y, hy, _⟩ := t _ hx
    obtain ⟨k, hk, uk⟩ := e.inverse y
    refine ⟨k, ⟨hx, y, hy, hk⟩, ?_⟩
    rintro j ⟨_, z, hz, g⟩
    obtain rfl := (t _ hx).unique hz hy
    exact uk j g
  obtain ⟨g, maps, eq⟩ := graph_of_total limit lt.le proper.le (fun _ _ p => p.1) cod total
  have m : InternalMap β δ alpha g := by
    apply InternalMap.of_bounded h (lt.trans b) (proper.trans b) maps
    intro Γ v x k hx hk
    let T : Obj β := ⟨S height, by rw [← C_eq_S limit]; exact (C_mem_S h).mpr b⟩
    have a := (n hx.lift .last).conj (e.native.bounded_raised h limit b hk.lift .last)
    apply ((Bounded.cut h (lt.trans b).le hx).conj ((Term.param T).simple.bex a)).congr
    intro w
    constructor
    · rintro ⟨cx, _, _, ⟨x', y, ex, ey, r⟩, k', y', ek, ey', t'⟩
      obtain rfl := show y = y' from Subtype.ext (ey.trans ey'.symm)
      have c : Cut δ x' := by rw [Cut, ex]; exact cx
      have p : Q x' k' := ⟨c, y, r, t'⟩
      rw [eq] at p
      obtain ⟨j, hj, a, z⟩ := p
      exact ⟨j, hj, a.trans ex, z.trans ek⟩
    · rintro ⟨i, hi, ex, ek⟩
      have p : Q (point limit (hi.trans lt)) (point limit ((maps i hi).trans proper)) := by
        rw [eq]
        exact ⟨i, hi, rfl, rfl⟩
      obtain ⟨_, y, r, v'⟩ := p
      exact ⟨mem_toZFSet_iff.mpr ⟨i, hi, ex⟩, ⟨y.val, S_mono b.le y.property⟩, y.property,
        ⟨_, y, ex, rfl, r⟩, _, y, ek, rfl, v'⟩
  have q : Native2 Mem Q := eq.symm ▸ (short_map h d m).native.native
  apply (q.chain e.native).congr
  intro w
  constructor
  · rintro ⟨k, ⟨cx, y, r, v'⟩, v''⟩
    exact ⟨cx, (e.list.single _ _ _ v' v'') ▸ r⟩
  · rintro ⟨cx, r⟩
    obtain ⟨k, p⟩ := e.list.onto (w 1)
    exact ⟨k, ⟨cx, w 1, r, p⟩, p⟩

end
end OrdinalRecursion.Splitting.Friedman
