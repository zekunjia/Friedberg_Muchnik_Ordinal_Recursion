module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ThresholdCardinals
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PartialBound

@[expose] public section

namespace OrdinalRecursion.Splitting.Window

open Order Ordinal High Approximation

universe u
variable {β : Ordinal.{u}}

theorem limit (h : IsSuccLimit β) : IsSuccLimit (theta β) := by
  rcases (theta_spec h (names h)).1.eq_or_lt with b|b
  · rwa [b]
  have m := theta_card h b
  exact m.isSuccLimit h (omega_le_theta h)

theorem indices (h : IsSuccLimit β) (t : theta β ≤ kappa β) :
    ∃ f, StrictMap β (kappa β) (theta β) f ∧
      ∀ w < theta β, ∃ b < kappa β, ∀ x < kappa β, b ≤ x → w < f x := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨d, J, n, s⟩ := theta_spec h (names h)
  have a : StrictGraph Mem (fun x i => J i x) := n.apply (.coord 1) (.coord 0)
  obtain ⟨W, r, p, u⟩ := strict_select h a
  let P x i := Cut (kappa β) x ∧ ∃ w, W x w ∧ fst w = i
  have v : StrictGraph Mem P := by
    have c := @Term.coord (Obj β) 2
    have nw : StrictGraph Mem W := (SigmaTwo.rejection r).congr fun _ => not_not
    have q := (simple_fst Term.last.simple).eq (c 1).lift.simple
    exact (SigmaOne.matrix (Bounded.cut h (cap h) (c 0))).strict.conj
      ((nw.apply (c 0).lift .last).conj (SigmaOne.matrix q).strict).ex
  have q (x i) (e : P x i) : J i x := by
    obtain ⟨_, y, g, rfl⟩ := e
    exact p _ _ g
  have tot : TotalOn (kappa β) P := by
    intro x c
    obtain ⟨w, e, k⟩ := u x (s.onto x)
    refine ⟨_, ⟨c, w, e, rfl⟩, ?_⟩
    rintro _ ⟨_, y, g, rfl⟩
    exact congrArg fst (k y g)
  obtain ⟨f, m, e⟩ := graph_of_total h (cap h) d (fun _ _ a => a.1)
    (fun i y g => s.domain _ _ (q i y g)) tot
  refine ⟨f, ⟨cap h, d, m, e ▸ v⟩, fun w hw => ?_⟩
  obtain ⟨b, l, g⟩ := partial_bound h ((limit h).succ_lt hw) t n
    (fun i x y _ _ _ => s.single i x y)
  refine ⟨b, l, fun x hx ge => lt_of_not_ge fun le => ?_⟩
  let X := point h (hx.trans_le (cap h))
  let Y := point h ((m x hx).trans_le d)
  have r : P X Y := by rw [e]; exact ⟨x, hx, rfl, rfl⟩
  exact ge.not_gt ((cut_point h _).1 (g Y X ((cut_point h _).2 (lt_succ_iff.2 le))
    ((cut_point h _).2 hx) (q _ _ r)))

end OrdinalRecursion.Splitting.Window
