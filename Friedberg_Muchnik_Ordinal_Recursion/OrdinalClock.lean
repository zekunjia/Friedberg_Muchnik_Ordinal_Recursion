module

public import Friedberg_Muchnik_Ordinal_Recursion.PrioritySchedule
public import Friedberg_Muchnik_Ordinal_Recursion.TotalStrict

@[expose] public section

namespace OrdinalRecursion

open Order Ordinal Pairing Priority

universe u
variable {β δ μ : Ordinal.{u}}

noncomputable abbrev Tick (β : Ordinal.{u}) := Set.Iio (kappa β)

namespace Schedule

noncomputable def first (i : Set.Iio δ) : Set.Iio δ :=
  ⟨(G i.val).1, (fst_le i.val).trans_lt i.property⟩

noncomputable def second (i : Set.Iio δ) : Set.Iio δ :=
  ⟨(G i.val).2, (snd_le i.val).trans_lt i.property⟩

noncomputable def clock (t : IsSuccLimit δ) (cl : ClosedPairs δ) :
    Clock (Set.Iio δ) where
  zero := ⟨0, t.pos⟩
  one := ⟨succ 0, t.succ_lt t.pos⟩
  pair i j := ⟨code i.val j.val, cl i.val j.val i.property j.property⟩

variable {t : IsSuccLimit δ} {cl : ClosedPairs δ}

@[simp] theorem first_pair (i j : Set.Iio δ) :
    first ((clock t cl).pair i j) = i := by
  apply Subtype.ext
  change (G (code i.val j.val)).1 = _
  rw [G_code]

@[simp] theorem second_pair (i j : Set.Iio δ) :
    second ((clock t cl).pair i j) = j := by
  apply Subtype.ext
  change (G (code i.val j.val)).2 = _
  rw [G_code]

@[simp] theorem pair_split (i : Set.Iio δ) :
    (clock t cl).pair (first i) (second i) = i :=
  Subtype.ext (code_G i.val)

theorem clock_laws (t : IsSuccLimit δ) (cl : ClosedPairs δ) :
    (clock t cl).Laws := by
  refine ⟨wellFounded_lt, fun n => ⟨⟨succ n.val, t.succ_lt n.property⟩,
    lt_succ n.val⟩, lt_succ (0 : Ordinal.{u}), fun v hi => succ_le_of_lt (show (0 : Ordinal.{u}) < v.val from hi),
    fun i => ⟨_, _, (pair_split i).symm⟩, ?_⟩
  intro a b x y
  change code a.val b.val < code x.val y.val ↔ _
  rw [code_lt_iff]
  have m (p q : Set.Iio δ) : (max p q).val = max p.val q.val := by
    rcases le_total p q with h | h
    · rw [max_eq_right h, max_eq_right (show p.val ≤ q.val from h)]
    · rw [max_eq_left h, max_eq_left (show q.val ≤ p.val from h)]
  simp only [← m, Subtype.val_inj, Subtype.coe_lt_coe]

theorem kappa_closed (h : IsSuccLimit β) (l : CofBelow β) : ClosedPairs (kappa β) :=
  fun _ _ => code_lt_cardinal h (kappa_mCardinal h l)
    (omega0_le_of_isSuccLimit (kappa_limit h))

noncomputable abbrev stageClock (h : IsSuccLimit β) (l : CofBelow β) : Clock (Tick β) :=
  clock (kappa_limit h) (kappa_closed h l)

theorem closed_below (t : IsSuccLimit δ) (cl : ClosedPairs δ) (u : ClosedPairs μ)
    {i j : Set.Iio δ} (hi : i.val < μ) (hj : j.val < μ) :
    ((clock t cl).pair i j).val < μ := u _ _ hi hj

end Schedule
end OrdinalRecursion
