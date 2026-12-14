module

public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Path.Bound
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Path.Finite

namespace OrdinalRecursion.Regular

@[expose] public section
open Ordinal Order Pairing
open Eval (pair)
universe u
variable {β : Ordinal.{u}}

theorem sparse_gap (h : IsSuccLimit β) (_hp : projectum β < β) (hd : projectumCof β = projectum β)
    {R : Obj β → Obj β → Prop}
    (internal : ∃ B, ∀ k x, R k x ↔ Mem (pair k x) B)
    (single : ∀ k x y, R k x → R k y → x = y)
    (sparse : ∀ k x, R k x → Cut (projectum β) k ∧ Cut (projectum β) x ∧
      ∃ i j, Mem i x ∧ Mem j x ∧ Reads (projectum β) i k k ∧ Mem i j)
    (δ : Ordinal.{u}) (lt : δ < projectum β) :
    ∃ x, Cut (projectum β) x ∧ ¬Cut δ x ∧ ¬∃ k, R k x := by
  rcases (omega0_le_of_isSuccLimit (projectum_limit h)).eq_or_lt with e | hw
  · obtain ⟨n, rfl⟩ := lt_omega0.mp (lt.trans_eq e.symm)
    exact Path.finite_gap h e.symm single sparse n
  obtain ⟨B, graph⟩ := internal
  have u : ∀ k x y : Obj β, Mem (pair k x) B → Mem (pair k y) B → x = y :=
    fun k x y a b => single k x y ((graph _ _).mpr a) ((graph _ _).mpr b)
  obtain ⟨j, hj, b⟩ := Path.bound h hd hw lt u
  by_contra! bad
  have all (t : Ordinal.{u}) (ht : t < projectum β) :
      ∃ a, Cut δ a ∧ ∃ n : ℕ, Path.Reaches (zeroObj h) B a (Path.num h n)
        (point h (ht.trans_le (projectum_le h))) := by
    induction t using WellFoundedLT.induction with
    | ind t ih =>
      let x := point h (ht.trans_le (projectum_le h))
      by_cases c : Cut δ x
      · refine ⟨x, c, 0, ?_⟩
        have z : Path.num h 0 = zeroObj h := (point_eq h _ _).mpr Nat.cast_zero
        rw [z]
        exact Path.base h _ _
      obtain ⟨k, g⟩ := bad x ((cut_point h _).mpr ht) c
      obtain ⟨r, hr, t', _, eq, f, p⟩ := Path.short h sparse g
      have te : t = t' := toZFSet_injective f
      have st := ((left_le _ _).trans_lt p).trans_eq te.symm
      obtain ⟨a, d, n, q⟩ := ih r st hr
      rw [eq] at g
      exact ⟨a, d, n + 1, Path.extend h q ((graph _ _).mp g)⟩
  obtain ⟨a, d, n, g⟩ := all j hj
  exact (lt_irrefl j) ((cut_point h _).mp (b a _ n d ((cut_point h _).mpr hj) g))

end
end OrdinalRecursion.Regular
