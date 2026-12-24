module

public import Friedberg_Muchnik_Ordinal_Recursion.Definability.Lookup
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.Enrollment
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanCalibration
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanWords

namespace OrdinalRecursion.Splitting.Friedman.Coding

@[expose] public section

open Ordinal Order Schedule

universe u

noncomputable abbrev Stage := StrictCofinalityIndex height.{u}
noncomputable abbrev stamp (n : Stage.{u}) := obj limit n

variable {m n : Stage.{u}} {r s x y : Obj height.{u}} {Γ : Type (u + 1)}
  {v : Scope Γ (Obj height.{u})} {N R : Γ → Obj height}

theorem time_lt (n : Stage.{u}) : n.val < omegaOne := n.property.trans_eq kappa_eq
theorem stamp_time (n : Stage.{u}) : Mem (stamp n) time :=
  (cut_point limit _).mpr (time_lt n)

theorem of_time (s : Mem x time) : ∃ n, x = stamp n :=
  of_cut limit (show Cut (kappa height) x by rw [kappa_eq]; exact s)

theorem time_row (s : Mem x time) : Mem x rows :=
  Ordinal.toZFSet_subset_toZFSet_iff.mpr one_lt_alpha.le s

theorem row_cut (s : Mem x rows) : Cut (projectum height) x := by rw [projectum_eq]; exact s

noncomputable def bound (x : Obj height.{u}) :=
  lookup limit rows (Graph omegaOne alephL x)

theorem bound_eq (n : Stage.{u}) :
    bound (stamp n) = point limit ((alephL_lt.mpr (time_lt n)).trans proper) :=
  lookup_eq limit ((cut_point limit _).mpr (alephL_lt.mpr (time_lt n)))
    ⟨_, time_lt n, rfl, rfl⟩ (fun _ _ g => g.right_unique ⟨_, time_lt n, rfl, rfl⟩)

theorem bound_row (n : Stage.{u}) : Mem (bound (stamp n)) rows := by
  rw [bound_eq]
  exact (cut_point limit _).mpr (alephL_lt.mpr (time_lt n))

theorem simple_bound (t : Simple v N) : Simple v (fun w => bound (N w)) := by
  have a := (enumeration limit.{u} proper).bounded (@Term.coord (Obj height) 2 0) (.coord 1)
  apply Simple.lookup limit (Term.param rows).simple
  exact a.subst_simple (f := fun w : Γ × Obj height => ![N w.1, w.2]) (by
    rintro _ ⟨i, rfl⟩
    exact Fin.cases t.lift (fun j => Fin.cases Term.last.simple (fun k => Fin.elim0 k) j) i)

theorem bound_mono (l : n ≤ m) : Included (bound (stamp n)) (bound (stamp m)) := by
  rw [bound_eq, bound_eq]
  exact fun _ u => Ordinal.toZFSet_subset_toZFSet_iff.mpr (alephL_mono.monotone l) u

theorem below (x : Mem r rows) : ∃ n, Mem r (bound (stamp n)) := by
  obtain ⟨a, ha, rfl⟩ := (cut_iff limit proper.le _).mp x
  obtain ⟨i, hi, e⟩ := cofinal ha
  exact ⟨⟨i, hi.trans_eq kappa_eq.symm⟩, by rw [bound_eq]; exact (point_mem limit _ _).mpr e⟩

theorem stamp_below (n : Stage.{u}) : Mem (stamp n) (bound (stamp n)) := by
  rw [bound_eq, stamp, obj, point_mem]
  rcases eq_or_ne n.val 0 with e | e
  · rw [e, alephL_zero]; exact omega0_pos
  · exact (time_lt n).trans_le (alephL_mono.monotone (one_le_iff_ne_zero.mpr e))

theorem two_below (n : Stage.{u}) : Included (Decision.two limit) (bound (stamp n)) := by
  rw [bound_eq]
  exact fun _ u => Ordinal.toZFSet_subset_toZFSet_iff.mpr
    ((isSuccLimit_omega0.succ_lt (isSuccLimit_omega0.succ_lt omega0_pos)).le.trans (alephL_mem _).1) u

def Earliest (r x : Obj height.{u}) :=
  Mem r (bound x) ∧ ∀ y, Mem y x → ¬Mem r (bound y)

noncomputable def entry (r : Obj height.{u}) := lookup limit time (Earliest r)

theorem simple_entry (a : Simple v R) : Simple v (fun w => entry (R w)) :=
  Simple.lookup limit (p := fun w => Earliest (R w)) (Term.param time).simple
    ((a.lift.mem (simple_bound Term.last.simple)).conj
      (Term.last.simple.ball (a.lift.lift.mem (simple_bound Term.last.simple)).neg))

theorem entry_spec (x : Mem r rows) :
    ∃ k, entry r = stamp k ∧ ∀ n, Mem r (bound (stamp n)) ↔ k ≤ n := by
  let D := {n : Stage.{u} | Mem r (bound (stamp n))}
  have ne : D.Nonempty := below x
  obtain ⟨k,e,b⟩ := wellFounded_lt.has_min D ne
  have a : Earliest r (stamp k) := by
    refine ⟨e, fun y u t => ?_⟩
    obtain ⟨j, rfl⟩ := of_time ((show Cut omegaOne (stamp k) from stamp_time k).of_mem u)
    exact b _ t ((obj_mem limit _ _).mp u)
  refine ⟨k, lookup_eq limit (stamp_time k) a ?_, fun n => ⟨fun p => le_of_not_gt (b n p),
    fun l => bound_mono l _ e⟩⟩
  intro y hy t
  obtain ⟨j,rfl⟩ := of_time hy
  exact (obj_eq limit _ _).mpr (le_antisymm (le_of_not_gt
    (fun l => t.2 _ ((obj_mem limit _ _).mpr l) e)) (le_of_not_gt (b _ t.1)))

end
end OrdinalRecursion.Splitting.Friedman.Coding
