module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ReportQueries
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FiniteInjury

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Report

open High Eval

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d e f : Γ → Obj β}
  {W A U m t x y z : Obj β}

open Decision Schedule Splitting.Priority

variable {h : IsSuccLimit β} {L : Ballot h} {ℓ : Obj β → Obj β}
  {H P Q R B Y r j k : Obj β}

namespace Run

variable {W : Obj β} (d : Run h W) {n m₀ u v₀ o : StrictCofinalityIndex β} {b : Obj β} {i : Bool}

noncomputable def stamp (u : StrictCofinalityIndex β) :=
  pair (d.row u) (d.H (next h u))

theorem masks_eq (u : StrictCofinalityIndex β) : masks (d.stamp u) = d.D u := by
  rw [masks, stamp, fst_pair, D]

theorem cancel : Withdraw h d.R i m z ↔
    ∃ u, z = d.stamp u ∧ d.Loss i u (fst m) ∧ Known (d.H (next h u)) m := by
  constructor
  · rintro ⟨v, e, m, q⟩
    obtain ⟨u, y⟩ := d.read_any v m
    rw [y, time, inc_obj] at v
    have f := d.at_time _ v
    rw [y, f] at q
    exact ⟨u, e.trans (congrArg₂ pair y f), q⟩
  · rintro ⟨u, rfl, a, b⟩
    simp only [Withdraw, stamp, fst_pair, snd_pair, time, inc_obj]
    exact ⟨d.valid _, trivial, d.present (next_gt h u), a, b⟩

theorem known : Known (d.H n) m ↔
    ∀ u < n, ¬ Mem (fst m) (d.D u) → Included (d.D u) (snd m) := by
  constructor
  · intro k u l
    exact k _ (d.present l)
  · intro k z m
    obtain ⟨u, l, rfl⟩ := d.read m
    exact k _ l

theorem known_all (a : Mem r (d.D n)) (u : StrictCofinalityIndex β) :
    Known (d.H u) (pair r (d.D n)) := by
  rw [known, fst_pair, snd_pair]
  exact fun _ _ b => d.mono (le_of_not_ge fun l => b (d.mono l r a))

theorem permanent (p : Known (d.H n) m) (a : Mem (fst m) (d.D n))
    (u : StrictCofinalityIndex β) : Known (d.H u) m := by
  rw [known] at p ⊢
  exact fun t _ b => p t (lt_of_not_ge fun l => b (d.mono l _ a)) b

theorem present_name (l : n ≤ u) (p : Known (d.H (next h u)) m)
    (q : Mem U (d.D n)) (a : RowAt U m t) : Mem (fst m) (d.D n) := by
  by_contra b
  have v := d.known.mp p n ((below_next h n u).mpr l) b _ q
  have y : (snd m).val.rank ≤ m.val.rank := by
    apply ZFSet.rank_le_iff.mpr
    intro z hz
    simp only [High.snd, High.sndCode, RudExpr.evalObj, RudExpr.mem_overPairs,
      RudExpr.eval_sing, ZFSet.mem_singleton] at hz
    obtain ⟨a, b, e, w⟩ := hz
    change ZFSet.pair a b = m.val at e
    rw [← e]
    exact (ZFSet.rank_lt_of_mem (show z ∈ b from w)).trans (OmegaRun.pair_rank _ _).2
  have e := (OmegaRun.pair_rank m.val t.val).1.trans (ZFSet.rank_lt_of_mem a)
  exact (e.trans (ZFSet.rank_lt_of_mem v)).not_ge y

def oracle (i : Bool) := X h W d.ℓ masks (Withdraw h d.R i)

theorem native (i : Bool) : Native1 Mem (d.oracle i) :=
  d.lag.works _ _ (fun x => simple_masks x) (withdraw_reject h d.cert.rejection i)

theorem positive_row (a : Mem r (d.D n)) :
    positive (d.oracle i) (tagSupport (pair r (d.D n)) W) ↔
      ¬ ∃ u, d.Loss i u r := by
  have v (w) (q : Withdraw h d.R i (pair r (d.D n)) w) : Small (masks w) := by
    obtain ⟨u, rfl, _⟩ := d.cancel.mp q
    rw [masks_eq]
    exact d.small _
  refine (full_row d.lag v).trans (not_congr ?_)
  constructor
  · rintro ⟨w, q⟩
    obtain ⟨u, _, p, _⟩ := d.cancel.mp q
    rw [fst_pair] at p
    exact ⟨_, p⟩
  · rintro ⟨u, p⟩
    exact ⟨_, d.cancel.mpr ⟨u, rfl, by rw [fst_pair]; exact p, d.known_all a _⟩⟩

theorem heavy (p : positive (d.oracle i) U) (b : ¬Light W m U)
    (f : Known (d.H (next h u)) m) (g : d.Loss i u (fst m)) : False := by
  obtain ⟨j, mj, a⟩ := d.lag.bound _ m (d.stamp u) (d.small u)
  refine b ⟨j, mj, fun t _ q => a t ?_⟩
  have z := (pair_X.mp (p _ q)).2 _ (d.cancel.mpr ⟨u, rfl, g, f⟩)
  rw [masks_eq] at z
  exact z

end Run
end Report
end OrdinalRecursion.Splitting
