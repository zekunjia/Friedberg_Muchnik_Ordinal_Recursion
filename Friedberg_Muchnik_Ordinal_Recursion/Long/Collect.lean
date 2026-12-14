module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Decide
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Parameters
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.BoundedRelation
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.FinishRule

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {P : Obj β → Obj β → Prop}

def BoundsTimes (β : Ordinal.{u}) (P : Obj β → Obj β → Prop) (x y : Obj β) : Prop :=
  ∀ m, Cut (OrdinalRecursion.kappa β) m →
    (Cut (OrdinalRecursion.kappa β) x ∧ Cut (OrdinalRecursion.kappa β) m ∧ P x m) → Mem m y

theorem bounded_times (h : IsSuccLimit β) (l : CofBelow β) (s : OrdinalRecursion.kappa β < theta β)
    (p : StrictGraph Mem P) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y : Γ → Obj β}
    (hx : Term v x) (hy : Term v y) :
    Bounded Mem v (fun w => BoundsTimes β P (x w) (y w)) :=
  .ball (.param (domain h l))
    ((p.bounded_binary h l s s hx.lift .last).implies (.mem .last hy.lift))

theorem Labels.collect (t : Labels h l ρ) (m : ¬t.AboveKappa) (p : StrictGraph Mem P)
    {finish : Set.Iio ρ → StrictCofinalityIndex β → Prop}
    (r : ∀ a n, P (t.labelObj a) (obj h n) ↔ finish a n)
    (b : Set.Iio ρ) (row : ∀ a, a < b → ∃ n, ∀ j, n ≤ j → ¬finish a j) :
    ∃ n, ∀ a, a < b → ∀ j, n ≤ j → ¬finish a j := by
  have le : ρ ≤ OrdinalRecursion.kappa β := le_of_not_gt m
  have bk := b.property.trans_le le
  have k : Cut (projectum β) (domain h l) :=
    (cut_point h _).mpr (t.long.trans_le (theta_le h (names h)))
  let R := fun x y => Mem x (t.labelObj b) ∧ First (domain h l) (BoundsTimes β P x) y
  have q : StrictGraph Mem R := by
    have c := @Term.coord (Obj β) 2
    have f := first_bounded (P := fun w : Fin 2 → Obj β => BoundsTimes β P (w 0))
      (Term.param (domain h l)).simple (c 1).simple (bounded_times h l t.long p (c 0) (c 1))
      (bounded_times h l t.long p (c 0).lift .last)
    exact SigmaOne.strict (.matrix ((Bounded.mem (c 0) (.param (t.labelObj b))).conj f))
  obtain ⟨n, g⟩ := bounded_partial h l bk (bk.trans t.long) q
    (fun _ _ z => z.1) (fun _ _ z => z.2.1) (fun _ _ _ u v => u.2.unique h k v.2)
  refine ⟨n, fun a ha j nj e => ?_⟩
  obtain ⟨u, z⟩ := row a ha
  have ax : Cut (OrdinalRecursion.kappa β) (t.labelObj a) :=
    (cut_point h _).mpr (a.property.trans_le le)
  have ex : BoundsTimes β P (t.labelObj a) (obj h u) := by
    intro x hx f
    obtain ⟨w, rfl⟩ := of_cut h hx
    exact (obj_mem h _ _).mpr (lt_of_not_ge fun ge => z w ge ((r a w).mp f.2.2))
  obtain ⟨y, v, _⟩ := first_of_exists h k (P := BoundsTimes β P (t.labelObj a))
    ⟨_, in_dom h l u, ex⟩
  have yn := g _ _ ⟨(t.labelObj_mem _ _).mpr ha, v⟩
  have jy := v.2.1 (obj h j) (obj_cut h _) ⟨ax, obj_cut h _, (r _ _).mpr e⟩
  obtain ⟨w, rfl⟩ := (in_domain h l).mp v.1
  exact nj.not_gt (lt_trans ((obj_mem h _ _).mp jy) ((obj_mem h _ _).mp yn))

end
end OrdinalRecursion.Long
