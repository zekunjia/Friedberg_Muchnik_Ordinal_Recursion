module

public import Friedberg_Muchnik_Ordinal_Recursion.Pairing.Cardinals
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Path.Walk

namespace OrdinalRecursion.Regular.Path

@[expose] public section

open Ordinal Order Pairing

universe u
variable {β : Ordinal.{u}} {R : Obj β → Obj β → Prop}

theorem double_le (n : ℕ) : ((↑(n+n) : Ordinal.{u})) ≤ code n n := by
  have s (m : ℕ) : ((↑(n+m) : Ordinal.{u})) ≤ code n m := by
    induction m with
    | zero => simpa only [Nat.add_zero, Nat.cast_zero] using (left_le (n : Ordinal.{u}) 0)
    | succ m ih =>
      rw [← Nat.add_assoc, Nat.cast_succ, ← succ_eq_add_one]
      exact succ_le_iff.mpr (ih.trans_lt (code_strictMono_right _
        (Nat.cast_lt.mpr (Nat.lt_succ_self m))))
  exact s n

theorem short (h : IsSuccLimit β)
    (sp : ∀ k x, R k x → Cut (projectum β) k ∧ Cut (projectum β) x ∧
      ∃ i j, Mem i x ∧ Mem j x ∧ Reads (projectum β) i k k ∧ Mem i j)
    {k x : Obj β} (a : R k x) :
    ∃ r, ∃ hr : r < projectum β, ∃ t < projectum β, k = point h (hr.trans_le (projectum_le h)) ∧
        x.val = t.toZFSet ∧ code r r < t := by
  obtain ⟨_, c, i, _, m, _, ⟨j, hj, e, f, g⟩, _⟩ := sp k x a
  obtain ⟨t, ht, b⟩ := mem_toZFSet_iff.mp c
  have eq := toZFSet_injective (f.trans g.symm)
  have le := (fst_le j).trans_lt hj
  refine ⟨_, le, t, ht, Subtype.ext f.symm, b.symm, ?_⟩
  have p : j < t := by
    rw [Mem, ← e, ← b, toZFSet_mem_toZFSet_iff] at m
    exact m
  rwa [show code (unpair j).1 (unpair j).1 =
    j by exact (congrArg (code (unpair j).1) eq).trans (code_unpair j)]

theorem finite_gap (h : IsSuccLimit β) (he : projectum β = ω)
    (single : ∀ k x y, R k x → R k y → x = y)
    (sp : ∀ k x, R k x → Cut (projectum β) k ∧ Cut (projectum β) x ∧
      ∃ i j, Mem i x ∧ Mem j x ∧ Reads (projectum β) i k k ∧ Mem i j)
    (n : ℕ) : ∃ x, Cut (projectum β) x ∧ ¬ Cut (n : Ordinal.{u}) x ∧ ¬ ∃ k, R k x := by
  by_contra! bad
  let w := omega0_le_of_isSuccLimit h
  let target := fun i : Fin (n + 1) => point h ((natCast_lt_omega0 (n+i.val)).trans_le w)
  have inputs (i : Fin (n + 1)) : ∃ a : Fin n, R (num h a.val) (target i) := by
    obtain ⟨k, e⟩ := bad (target i)
      ((cut_point h _).mpr ((natCast_lt_omega0 _).trans_eq he.symm))
      (mt (cut_point h _).mp (Nat.cast_le.mpr (Nat.le_add_right n i.val)).not_gt)
    obtain ⟨r, hr, t, _, u, v, g⟩ := short h sp e
    have lt : r < n := by
      by_contra! p
      have c : (↑(n+n) : Ordinal.{u}) ≤ code r r :=
        (double_le n).trans (((code_strictMono_left _).monotone p).trans
          ((code_strictMono_right _).monotone p))
      have it : (↑(n+i.val) : Ordinal.{u}) = t := toZFSet_injective v
      rw [← it] at g
      exact (not_lt_of_ge (Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) n))
        (Nat.cast_lt.mp (c.trans_lt g))
    obtain ⟨j, rfl⟩ := lt_omega0.mp (lt.trans (natCast_lt_omega0 n))
    exact ⟨⟨j, Nat.cast_lt.mp lt⟩, by rw [u] at e; exact e⟩
  choose f p using inputs
  have inj : Function.Injective f := by
    intro i j eq
    have a := p i
    rw [eq] at a
    have b := (point_eq h _ _).mp (single _ _ _ a (p j))
    exact Fin.ext (Nat.add_left_cancel (Nat.cast_injective b))
  have c := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin, Fintype.card_fin] at c
  exact (Nat.not_succ_le_self n) c

end
end OrdinalRecursion.Regular.Path
