module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PriorityWindows
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.WindowBounds

@[expose] public section

namespace OrdinalRecursion.Splitting.Priority

open Order Ordinal Schedule Approximation

universe u
variable {β : Ordinal.{u}}

theorem windows_exist (h : IsSuccLimit β) (t : theta β ≤ kappa β) : Nonempty (Windows h) := by
  obtain ⟨F, g, f, s, v, m⟩ := general_window_bounds h t
  obtain ⟨b, J, r, l⟩ := theta_spec h (names h)
  obtain ⟨Q, n, e⟩ := r.rejection h
  have final (u) (a : u < tau β) : g u < theta β := by
    obtain ⟨j, p, k⟩ := v u a
    rw [← k j p le_rfl]
    exact f _ a _ p
  have ready (u) (a : u < tau β) :
      ∃ c : StrictCofinalityIndex β, ∀ j ≥ c,
        Cell (tau β) F (point h (a.trans_le (tau_cap h))) (obj h j)
          (point h ((final u a).trans_le b)) := by
    obtain ⟨j, p, k⟩ := v u a
    refine ⟨⟨j, p⟩, fun i d => ⟨u, a, i.val, i.property, rfl, rfl, ?_⟩⟩
    exact congrArg toZFSet (k i.val i.property d)
  refine ⟨Cell (tau β) F, J, Q, s, ?_, ?_, ?_, l, n, e⟩
  · intro k z u p
    obtain ⟨i, a, rfl⟩ := (cut_iff h (tau_cap h) k).1 u
    obtain ⟨j, d, rfl⟩ := (cut_iff h (cap h) z).1 p
    refine ⟨point h ((f _ a _ d).trans_le b), ⟨i, a, j, d, rfl, rfl, rfl⟩, ?_⟩
    rintro y ⟨x, _, z, _, u, v, eq⟩
    obtain rfl : x = i := toZFSet_injective u
    obtain rfl : z = j := toZFSet_injective v
    exact Subtype.ext eq.symm
  · intro k u
    obtain ⟨i, a, rfl⟩ := (cut_iff h (tau_cap h) k).1 u
    exact ⟨_, (cut_point h _).2 (final _ a), ready i a⟩
  · intro j v
    obtain ⟨y, d, rfl⟩ := (cut_iff h b j).1 v
    obtain ⟨u, a, p⟩ := m y d
    exact ⟨_, (cut_point h _).2 a, _, (point_mem h _ _).2 p, ready u a⟩

end OrdinalRecursion.Splitting.Priority
