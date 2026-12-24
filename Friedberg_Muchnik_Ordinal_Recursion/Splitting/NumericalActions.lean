module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalTree

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical.Inversion

open Ordinal Order
open scoped Classical Computability

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {R S : ℕ → Prop} {e : Enumeration h}
  {f : Trace} {G : Growth} {s d p k t a b i j : ℕ}

theorem at_pair {x : ℕ} : Nat.pair (fst x) (snd x) = x := Nat.pair_unpair _

theorem pair_earlier (a : k ≤ t) (b : t < s) (c : d ≤ s) : Nat.pair t k < Nat.pair s d :=
  pair_order (.inl (by rw [max_eq_left a, max_eq_left c]; exact b))

theorem before_eq (hn : t < s) : before f s t = f t := ite_eq_left hn

theorem before_visit (hd : d ≤ s) (ht : t < s) :
    visit (before f (Nat.pair s d)) d p t ↔ visit f d p t := by
  by_cases h : d ≤ t
  · simp only [visit, before_eq (pair_earlier h ht hd)]
  · simp [visit, h]

theorem before_acts (hd : d ≤ s) (ht : t < s) :
    acts (before f (Nat.pair s d)) d p t ↔ acts f d p t := by
  by_cases h : d ≤ t
  · simp only [acts, token, before_visit hd ht, before_eq (pair_earlier h ht hd)]
  · simp [acts, visit, h]

theorem before_threshold (hd : d ≤ s) :
    threshold (before f (Nat.pair s d)) d p s b ↔ threshold f d p s b := by
  unfold threshold
  apply or_congr_right
  apply and_congr
  · exact exists_congr fun x => and_congr_right fun m => and_congr (before_visit hd m) Iff.rfl
  · exact forall_congr' fun x => forall_congr' fun m =>
      not_congr (and_congr (before_acts hd m) Iff.rfl)

theorem before_counter (hd : d ≤ s) :
    counter (before f (Nat.pair s d)) d p s = counter f d p s := by
  apply le_antisymm
  · exact Nat.find_min' _ ((before_threshold hd).mpr (Nat.find_spec (threshold_exists _ _ _ _)))
  · exact Nat.find_min' _ ((before_threshold hd).mp (Nat.find_spec (threshold_exists _ _ _ _)))

theorem before_stopped (hd : d ≤ s) :
    stopped (before f (Nat.pair s d)) d p s ↔ stopped f d p s :=
  exists_congr fun _ => and_congr_right fun m => before_acts hd m

theorem before_enter (u : Nat.pair a (2 * fst j) < t) :
    enter (before f t) j a ↔ enter f j a := by
  unfold enter
  dsimp only
  simp only [token, before_eq u]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun b =>
    exists_congr fun x => and_congr_right fun m => and_congr_right fun _ => ?_
  have k : Nat.pair x (2 * fst j) < t :=
    lt_of_le_of_lt ((show StrictMono (fun x => Nat.pair x (2 * fst j)) from
      fun _ _ y => Nat.pair_lt_pair_left _ y).monotone (by omega)) u
  rw [before_eq k]

theorem before_seen : seen (before f t) t j ↔ seen f t j :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_right fun u => before_enter u

theorem before_trial : trial e R (before f t) t ↔ trial e R f t := by
  simp only [trial, before_seen]

theorem step_eq (m : TraceSpec e R G f) (hd : d ≤ s) :
    let p := address f s d
    let b := counter f d p s
    f (Nat.pair s d) = Nat.pair p
      (if d = 2 * (d/2) then if G (d/2) b s then 0 else b + 1
       else if stopped f d p s ∨ trial e R f (Nat.pair s d) then 0 else 1) := by
  have a : address (before f (Nat.pair s d)) s d = address f s d := by
    by_cases z : d = 0
    · simp [address, z]
    · simp only [address, z, ite_false, before_eq (Nat.pair_lt_pair_right s
        (show d-1 < d by omega))]
  refine (m.2 _).trans ?_
  unfold step
  simp only [fst, snd, Nat.unpair_pair, a, before_counter hd]
  by_cases z : stopped f d (address f s d) s ∨ trial e R f (Nat.pair s d)
  · have y := ((or_congr (before_stopped hd) before_trial).mpr z)
    simp only [ite_eq_left y, ite_eq_left z]
  · have y := mt (or_congr (before_stopped hd) before_trial).mp z
    simp only [ite_eq_right y, ite_eq_right z]

theorem visit_iff (m : TraceSpec e R G f) :
    visit f d p s ↔ d ≤ s ∧ address f s d = p := by
  apply and_congr_right
  intro b
  rw [step_eq m b]
  simp only [fst, Nat.unpair_pair]

theorem predecessor (m : TraceSpec e R G f) (a : visit f (d+1) p s) :
    visit f d (fst p) s ∧ token f d s = snd p := by
  obtain ⟨b, q⟩ := (visit_iff m).mp a
  simp [address] at q
  exact ⟨⟨by omega, congrArg fst q⟩, congrArg snd q⟩

theorem successor (m : TraceSpec e R G f) (a : visit f d p s) (b : d < s) :
    visit f (d+1) (Nat.pair p (token f d s)) s := by
  apply (visit_iff m).mpr
  refine ⟨b, ?_⟩
  simp only [address, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  rw [← a.2]
  exact at_pair.symm

theorem marker (m : TraceSpec e R G f) (v : visit f (2*i) p s) :
    token f (2*i) s = if G i (counter f (2*i) p s) s then 0 else counter f (2*i) p s + 1 := by
  have q := (visit_iff m).mp v
  unfold token
  rw [step_eq m q.1]
  simp [snd, q.2]

theorem test (m : TraceSpec e R G f) (v : visit f (2*i+1) p s) :
    token f (2*i+1) s = 0 ↔ stopped f (2*i+1) p s ∨ trial e R f (Nat.pair s (2*i+1)) := by
  have q := (visit_iff m).mp v
  unfold token
  rw [step_eq m q.1]
  simp [snd, q.2, show 2*i+1 ≠ 2*((2*i+1)/2) by omega]
  tauto

end OrdinalRecursion.Splitting.Numerical.Inversion
