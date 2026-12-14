module

public import Friedberg_Muchnik_Ordinal_Recursion.OrdinalSubset.Quiet

namespace OrdinalRecursion.OrdinalSubset

@[expose] public section

open Order Ordinal HighOrdinal
open High (field snd snd_pair fst fst_pair simple_fst simple_snd simple_field simple_matrix)
open Eval (pair)

universe u

open Balanced renaming isLimit → limit

variable {β : Ordinal.{u}} [Balanced β] {p : Predicate β} {hp : Checked p}
  {d r q H L Y k a x z : Obj β} {i : Bool} {n m t : CofinalityIndex β}

namespace Construction

variable (s : Construction β)

omit [Balanced β] in
theorem same_key {k' b : Obj β}
    (u : Pairing.Reads (projectum β) x k a) (v : Pairing.Reads (projectum β) x k' b) :
    k = k' := by
  obtain ⟨i, _, e, f, _⟩ := u
  obtain ⟨j, _, g, h, _⟩ := v
  obtain rfl := toZFSet_injective (e.trans g.symm)
  exact Subtype.ext (f.symm.trans h)

def Available (k x a z : Obj β) : Prop :=
  Pairing.Reads (projectum β) a k z ∧ Sparse a x ∧ ∀ n d, s.Acts n d →
    a ≠ address d ∧ (Mem (High.field 0 d) k → ¬ Mem x (High.field 5 d))

theorem free_interval (hk : Cut (projectum β) k) :
    ∃ b < projectum β, ∀ x, Cut (projectum β) x → ¬ Cut b x → ∃ a z, s.Available k x a z := by
  obtain ⟨i, hi, rfl⟩ := (cut_iff limit (projectum_le limit) k).mp hk
  obtain ⟨j, hj, v⟩ := s.global_bound ((projectum_limit limit).succ_lt hi)
  let a := Pairing.code i j
  have ha : a < projectum β := Pairing.code_lt_projectum limit hi hj
  let d := Pairing.code a a
  have hd : d < projectum β := Pairing.code_lt_projectum limit ha ha
  have hv := (projectum_limit limit).succ_lt hd
  have hb := (projectum_limit limit).succ_lt hv
  have jb : j ≤ succ (succ d) :=
    (Pairing.right_le i j).trans ((Pairing.left_le a a).trans
      ((le_succ d).trans (le_succ _)))
  let A := point limit (ha.trans s.projectum_lt)
  let Z := point limit (hj.trans s.projectum_lt)
  let D := point limit (hd.trans s.projectum_lt)
  let V := point limit (hv.trans s.projectum_lt)
  have ra : Pairing.Reads (projectum β) A (point limit (hi.trans s.projectum_lt)) Z :=
    ⟨a, ha, rfl, by simp only [a, Pairing.unpair_code]; rfl,
      by simp only [a, Pairing.unpair_code]; rfl⟩
  have rd : Pairing.Reads (projectum β) D A A :=
    ⟨d, hd, rfl, by simp only [d, Pairing.unpair_code]; rfl,
      by simp only [d, Pairing.unpair_code]; rfl⟩
  refine ⟨_, hb, ?_⟩
  intro x hx ex
  obtain ⟨l, hl, rfl⟩ := (cut_iff limit (projectum_le limit) x).mp hx
  have lt : succ d < l := succ_le_iff.mp (le_of_not_gt (fun g =>
    ex ((cut_point limit _).mpr g)))
  refine ⟨A, Z, ra, ⟨(cut_point limit _).mpr ha, hx, D,
    (point_mem limit _ _).mpr ((lt_succ d).trans lt), V, (point_mem limit _ _).mpr lt, rd,
    (point_mem limit _ _).mpr (lt_succ d)⟩, ?_⟩
  intro n r h
  constructor
  · intro e
    have rw := h.ok.2.2.1.1
    rw [← e] at rw
    have eq := same_key rw ra
    have u := h.address_below (v n r h (eq.symm ▸ (cut_point limit _).mpr (lt_succ i)))
    rw [← e] at u
    exact (Pairing.right_le i j).not_gt ((cut_point limit _).mp u)
  · intro hkey m
    have u : Cut (succ i) (High.field 0 r) := (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans
      hkey ((cut_point limit _).mpr (lt_succ i))
    have below : Cut j (point limit (hl.trans s.projectum_lt)) :=
      (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans (h.ok.2.1.2.2 _ m hx) (v n r h u)
    exact ex (toZFSet_subset_toZFSet_iff.mpr jb below)

end Construction
end
end OrdinalRecursion.OrdinalSubset
