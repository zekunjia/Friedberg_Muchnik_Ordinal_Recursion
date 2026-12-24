module

public import Friedberg_Muchnik_Ordinal_Recursion.High.Objects
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.Enrollment

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Priority

open High Eval

variable (h : IsSuccLimit β) {R E : Obj β → Obj β → Prop} {ℓ : Obj β → Obj β}
  {i j k m n s t q r x y z P U H G : Obj β}

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d e f : Γ → Obj β}

noncomputable def inc (i : Obj β) := (ops h).union i ((ops h).singleton i)

theorem mem_inc : Mem x (inc h i) ↔ Mem x i ∨ x = i :=
  ((ops h).union_spec _ _ _).trans (or_congr Iff.rfl ((ops h).singleton_spec _ _))

theorem simple_inc (u : Simple v a) : Simple v (fun w => inc h (a w)) := by
  intro Δ s g t F f
  have B := (u.subst t).ball f
  have Y := f.subst_simple (f := fun w => (w, a (g w))) (by
    intro _ z
    cases z with
    | last => exact u.subst t
    | prev z => exact (Term.var z).simple)
  exact (B.conj Y).congr fun _ => ⟨fun ⟨r, y⟩ x m => (mem_inc h |>.mp m).elim
    (r x) (fun l => by subst x; exact y), fun a => ⟨fun x y => a x ((mem_inc h).mpr (.inl y)),
      a _ ((mem_inc h).mpr (.inr rfl))⟩⟩

open Schedule

theorem below_next (i j : StrictCofinalityIndex β) : i < next h j ↔ i ≤ j :=
  show i.val < succ j.val ↔ i.val ≤ j.val from lt_succ_iff

@[simp] theorem inc_obj (n : StrictCofinalityIndex β) :
    inc h (obj h n) = obj h (next h n) := by
  apply obj_ext
  intro x
  rw [mem_inc]
  by_cases c : Cut (kappa β) x
  · obtain ⟨j, rfl⟩ := of_cut h c
    rw [obj_mem, obj_eq, obj_mem, below_next, le_iff_lt_or_eq]
  · exact iff_of_false (fun p => p.elim (fun y => c ((obj_cut h n).of_mem y))
      (fun y => c (y.symm ▸ obj_cut h n))) (fun y => c ((obj_cut h _).of_mem y))

noncomputable def name (k r H : Obj β) := pair k (pair r H)

noncomputable def data (z : Obj β) := fst (snd z)

noncomputable def loc (z : Obj β) := fst (fst (data z))

noncomputable def key (z : Obj β) := fst (loc z)

def Active (z : Obj β) := data z ≠ (ops h).empty

def Earlier (H r k : Obj β) :=
  ∃ z, Mem z H ∧ Active h z ∧ ¬ Mem (fst z) r ∧ ¬ Mem k (key z)

def RealAction (z : Obj β) := Active h z ∧ snd (data z) ≠ (ops h).empty

def Named (H Y : Obj β) :=
  ∃ z, Mem z H ∧ RealAction h z ∧ fst (data z) = Y

def Version (H k V : Obj β) :=
  ∀ z, Mem z V ↔ Mem z H ∧ Active h z ∧ Mem (key z) k

theorem simple_data (u : Simple v a) : Simple v (fun w => data (a w)) :=
  simple_fst (simple_snd u)

theorem simple_loc (u : Simple v a) : Simple v (fun w => loc (a w)) :=
  simple_fst (simple_fst (simple_data u))

theorem simple_key (u : Simple v a) : Simple v (fun w => key (a w)) :=
  simple_fst (simple_loc u)

theorem bounded_active (u : Simple v a) : Bounded Mem v (fun w => Active h (a w)) :=
  ((simple_data u).eq (Term.param (ops h).empty).simple).neg

theorem bounded_earlier (u : Simple v a) (t : Simple v b) (k : Simple v c) :
    Bounded Mem v (fun w => Earlier h (a w) (b w) (c w)) :=
  u.bex ((bounded_active h Term.last.simple).conj
    (((simple_fst Term.last.simple).mem t.lift).neg.conj (k.lift.mem (simple_key Term.last.simple)).neg))

theorem bounded_real (u : Simple v a) : Bounded Mem v (fun w => RealAction h (a w)) :=
  (bounded_active h u).conj (((simple_snd (simple_data u)).eq (Term.param (ops h).empty).simple).neg)

theorem bounded_named (u : Simple v a) (t : Simple v b) :
    Bounded Mem v (fun w => Named h (a w) (b w)) :=
  u.bex ((bounded_real h Term.last.simple).conj
    ((simple_fst (simple_data Term.last.simple)).eq t.lift))

theorem bounded_version (u : Simple v a) (t : Simple v b) (k : Simple v c) :
    Bounded Mem v (fun w => Version h (a w) (b w) (c w)) := by
  have n := (bounded_active h (Term.last (v := v)).simple).conj
    ((simple_key Term.last.simple).mem t.lift)
  exact ((k.ball ((u.lift.mem_term .last).conj n)).conj
    (u.ball (n.implies (k.lift.mem_term .last)))).congr fun _ =>
      ⟨fun ⟨x, y⟩ z => ⟨x z, fun ⟨r, s⟩ => y z r s⟩,
        fun p => ⟨fun z => (p z).mp, fun z r s => (p z).mpr ⟨r, s⟩⟩⟩

theorem version (H k : Obj β) : ∃ V, Version h H k V :=
  Bounded.separate (p := fun z => Active h z ∧ Mem (key z) k)
    ((bounded_active h (Term.coord 0).simple).conj
      ((simple_key (Term.coord 0).simple).mem (Term.param k).simple)) H

theorem version_unique (a : Version h H k x) (b : Version h H k y) : x = y :=
  obj_ext fun z => (a z).trans (b z).symm

theorem pair_not_empty (x y : Obj β) : pair x y ≠ (ops h).empty := by
  intro e
  have m : Mem ((ops h).singleton x) (pair x y) := ZFSet.mem_pair.mpr (.inl rfl)
  exact (ops h).empty_spec _ (e ▸ m)

end Priority
end OrdinalRecursion.Splitting
