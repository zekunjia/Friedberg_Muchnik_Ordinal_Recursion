module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalSeparation
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalPath

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical.Inversion

open Ordinal Order
open scoped Classical Computability

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {R S J A Q : ℕ → Prop} {e : Enumeration h}
  {f : Trace} {G : Growth} {s d p k t a b i j : ℕ}

theorem stopping (m : TraceSpec e R G f) (v : Often (visit f (2*i+1) p)) :
    Halts e R (target f) i ↔ ∃ s, acts f (2*i+1) p s := by
  constructor
  · rintro ⟨w, u⟩
    simp only [Bad, not_or, not_not] at u
    obtain ⟨s, l, a⟩ := v (max w (bound (Nat.pair i w)))
    refine ⟨s, a, (test m a).mpr (.inr ⟨w, by simp [fst]; omega, ?_⟩)⟩
    simp only [fst, snd, Nat.unpair_pair, show (2*i+1)/2 = i by omega]
    refine ⟨by omega, u.1, ?_⟩
    rintro j b ⟨x, t, _, _, z⟩
    exact u.2 ⟨j, b, x, t, z⟩
  · intro u
    let s := Nat.find u
    have a : acts f (2*i+1) p s := Nat.find_spec u
    have t : ¬ stopped f (2*i+1) p s := fun ⟨k, b, w⟩ => Nat.find_min u b w
    obtain ⟨w, _, b⟩ := ((test m a.1).mp a.2).resolve_left t
    simp only [fst, snd, Nat.unpair_pair, show (2*i+1)/2 = i by omega] at b
    refine ⟨w, fun x => x.elim (fun y => y b.2.1) ?_⟩
    rintro ⟨j, h, l, r⟩
    have q : node f (2*i+1) s = p := a.1.2
    exact b.2.2 j h ⟨l, permanence m a.1.1 (q.symm ▸ v) a.2 (q.symm ▸ t) (h.trans_le b.1) r⟩

theorem halts_le (m : TraceSpec e R G f) (g : GrowthSpec R S G)
    (j : Jump R J) (u : D S J) : D S (Halts e R (target f)) := by
  obtain ⟨z, b, _, _, v⟩ := path m g j u
  have k : ComputedTrace R (fun _ => f) := fun _ => m.1.comp
  have a := jump_decide j u (P := fun n => acts f (fst n) (snd n))
    (acts_d k (first Total.left) (second Total.left) Total.right)
  have c := suc (mul (constant 2) (Total.id (R := S)))
  convert comp a (c.pair (b.comp c)) using 2
  rename_i i
  simpa only [fst, snd, Nat.unpair_pair] using stopping m (i := i) (v (2*i+1))

theorem limit (m : TraceSpec e R G f) (g : GrowthSpec R S G)
    (j : Jump R J) (u : D S J) (i : ℕ) :
    ∃ a, ∀ t, a ≤ t → (S i ↔ ¬ target f (Nat.pair i t)) := by
  by_cases a : S i
  · obtain ⟨b, x⟩ := finite_actions m g a
    refine ⟨b, fun t w => iff_of_true a ?_⟩
    rintro ⟨s, z⟩
    simp only [enter, fst, snd, Nat.unpair_pair] at z
    exact (x s (w.trans z.2.2.1)).elim (fun q => q z.2.1) (not_lt.mpr z.1)
  · obtain ⟨z, _, _, _, v⟩ := path m g j u
    obtain ⟨s, _, y⟩ := v (2*i) 0
    refine ⟨s, fun t w => iff_of_false a (not_not.mpr ?_)⟩
    obtain ⟨b, r, c⟩ := infinite_actions m g a (v (2*i)) t
    refine ⟨b, ?_⟩
    simp only [enter, fst, snd, Nat.unpair_pair]
    exact ⟨c.1.1, c.2, r, s, Nat.lt_succ_of_le w, y.1, y.2.trans c.1.2.symm⟩

theorem limit_le (j : Jump R J) (a : D R A)
    (k : ∀ i, ∃ b, ∀ t, b ≤ t → (S i ↔ ¬ A (Nat.pair i t))) : D J S := by
  let p (i b : ℕ) := ¬ ∃ t, b ≤ t ∧ bit A (Nat.pair i t) ≠ bit A (Nat.pair i b)
  have y : D J (fun n => p (fst n) (snd n)) := by
    apply neg
    apply jump_decide j TuringReducible.rfl
    exact both (le (second Total.left) Total.right)
      (neg (eq ((total_iff.mp a).comp ((first Total.left).pair Total.right))
        ((total_iff.mp a).comp ((first Total.left).pair (second Total.left)))))
  have l (i) : ∃ b, p i b := by
    obtain ⟨b, z⟩ := k i
    refine ⟨b, ?_⟩
    rintro ⟨t, c, w⟩
    have h := not_iff_not.mp ((z t c).symm.trans (z b le_rfl))
    by_cases q : A (Nat.pair i t)
    · exact w ((bit_zero.mpr q).trans (bit_zero.mpr (h.mp q)).symm)
    · exact w ((bit_one.mpr q).trans (bit_one.mpr (mt h.mpr q)).symm)
  have q := minimum (p := p) y l
  convert neg (comp (a.trans j.above) (Total.id.pair q)) using 2
  rename_i i
  obtain ⟨b, z⟩ := k i
  let n := @Nat.find (p i) (fun _ => Classical.propDecidable _) (l i)
  have r : p i n := @Nat.find_spec (p i) (fun _ => Classical.propDecidable _) (l i)
  have d : bit A (Nat.pair i (max b n)) = bit A (Nat.pair i n) :=
    not_not.mp fun v => r ⟨_, le_max_right _ _, v⟩
  exact (z _ (le_max_left b n)).trans (not_congr (bit_zero.symm.trans
    (d ▸ bit_zero)))

theorem invert (e : Enumeration h) (r : Oracle h R) (j : Jump R J)
    (hc : sigmaOneCof β < β) (a : CE J S) (u : D S J) :
    ∃ A, CE R A ∧ oracle (Halts e R A) ≡ᵀ oracle S := by
  obtain ⟨G, g⟩ := growth_exists e r j hc a
  obtain ⟨f, m⟩ := trace_exists e r g.1
  have b := target_ce m.1
  exact ⟨_, b, halts_le m g j u,
    limit_le (halts_jump e r b) (merge_right _ _) (limit m g j u)⟩

end OrdinalRecursion.Splitting.Numerical.Inversion
