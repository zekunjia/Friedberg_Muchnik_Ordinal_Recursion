module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalActions
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.HalfJump
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalEndpoints

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical.Inversion

open Ordinal Order Eval
open scoped Classical Computability

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {R S J : ℕ → Prop} {e : Enumeration h}
  {f : Trace} {G : Growth} {s d p k t a b i j : ℕ}

theorem collect {P : ℕ → ℕ → Prop} {b : ℕ} (p : ∀ i < b, ∃ n, P i n) :
    ∃ t, ∀ i < b, ∃ n < t, P i n := by
  induction b with
  | zero => exact ⟨0, by simp⟩
  | succ b ih =>
    obtain ⟨u, m⟩ := ih fun i y => p i (Nat.lt_succ_of_lt y)
    obtain ⟨z, a⟩ := p b b.lt_succ_self
    refine ⟨max u (z+1), fun i c => ?_⟩
    rcases (Nat.le_of_lt_succ c).eq_or_lt with rfl | h
    · exact ⟨z, by omega, a⟩
    · obtain ⟨w, r, g⟩ := m i h
      exact ⟨w, by omega, g⟩

theorem growth_exists (e : Enumeration h) (r : Oracle h R) (j : Jump R J)
    (hc : sigmaOneCof β < β) (a : CE J S) : ∃ G, GrowthSpec R S G := by
  obtain ⟨X, n, m, w⟩ := recursive_weak_oracle h hc (diagonal_native h)
  obtain ⟨F, u, p⟩ := ((strict_iff_ce e r j n m w).mpr a).rejection h
  have d : Native2 Mem (fun x y => ∃ z, At h e.E y z ∧ F x z) := by
    have c (i : Fin 2) := (@Term.coord (Obj β) 2 i).lift
    exact ((e.graph.apply (c 1) .last).conj (u.apply (c 0) .last)).ex
  obtain ⟨k, l⟩ := r.universal _ (on_numbers d)
  have eq (i j : ℕ) : F (tag h i) (e.E j) ↔
      ∃ z, R (Nat.pair k (Nat.pair (Nat.pair i j) z)) := by
    simpa only [Nat.unpair_pair, at_tag, exists_eq_left'] using l (Nat.pair i j)
  refine ⟨fun i b s => ∀ j < b+1, ∃ z < s, R (Nat.pair k (Nat.pair (Nat.pair i j) z)),
    ?_, ?_, ?_⟩
  · intro x y z a b c
    apply ball (suc b)
    apply bex (c.comp Total.left)
    exact comp TuringReducible.rfl ((constant k).pair
      ((((a.comp Total.left).comp Total.left).pair (Total.right.comp Total.left)).pair Total.right))
  · intro i t
    obtain ⟨y, v⟩ := (p (tag h i)).mp ((numbers_tag h).mpr t)
    refine ⟨e.E.symm y, fun b s g => ?_⟩
    by_contra! k
    obtain ⟨z, _, w⟩ := g (e.E.symm y) (Nat.lt_succ_of_le k)
    exact v (by simpa using (eq _ _).mpr ⟨_, w⟩)
  · intro i t b
    have q (j : ℕ) : F (tag h i) (e.E j) :=
      not_not.mp fun u => t ((numbers_tag h).mp ((p _).mpr ⟨_, u⟩))
    obtain ⟨a, u⟩ := collect (b := b + 1) fun j _ => (eq _ _).mp (q j)
    refine ⟨a, fun s c j l => ?_⟩
    obtain ⟨z, g, v⟩ := u j l
    exact ⟨z, g.trans_le c, v⟩

theorem counter_spec (v : visit f d p s) :
    (∃ t ≤ counter f d p s, visit f d p t) ∧
    (∀ t < s, acts f d p t → t < counter f d p s) := by
  have u : threshold f d p s (counter f d p s) := Nat.find_spec (threshold_exists _ _ _ _)
  rcases u with m | ⟨⟨t, _, a, b⟩, c⟩
  · exact ⟨⟨s, m.ge, v⟩, fun t k _ => k.trans_le m.ge⟩
  · exact ⟨⟨t, b, a⟩, fun t l n => lt_of_not_ge fun y => c t l ⟨n, y⟩⟩

theorem counter_stable (a : visit f d p s) (b : s ≤ t)
    (u : ∀ j, s ≤ j → j < t → ¬ acts f d p j) :
    counter f d p t = counter f d p s := by
  rcases b.eq_or_lt with rfl | b
  · rfl
  have cs := counter_spec a
  have y : counter f d p s ≤ s := Nat.find_min' _ (show threshold f d p s s from .inl rfl)
  apply le_antisymm
  · obtain ⟨k, g, v⟩ := cs.1
    refine Nat.find_min' (threshold_exists _ _ _ _)
      (.inr ⟨⟨k, g.trans_lt (y.trans_lt b), v, g⟩, fun j l x => ?_⟩)
    rcases lt_or_ge j s with h | h
    · exact (cs.2 j h x.1).not_ge x.2
    · exact u j h l x.1
  · rcases le_or_gt s (counter f d p t) with k | k
    · exact y.trans k
    have z : threshold f d p t (counter f d p t) := Nat.find_spec (threshold_exists _ _ _ _)
    obtain ⟨⟨w, _, h, g⟩, no⟩ := z.resolve_left (k.trans b).ne
    exact Nat.find_min' _ (.inr ⟨⟨w, g.trans_lt k, h, g⟩, fun j l => no j (l.trans b)⟩)

def Often (p : ℕ → Prop) := ∀ n, ∃ t, n ≤ t ∧ p t

theorem marker_active (m : TraceSpec e R G f) (v : visit f (2*i) p s) :
    acts f (2*i) p s ↔ G i (counter f (2*i) p s) s := by
  rw [acts, marker m v]
  simp [v]

theorem finite_actions (m : TraceSpec e R G f) (g : GrowthSpec R S G) (a : S i) :
    ∃ b, ∀ s, b ≤ s → token f (2*i) s ≠ 0 ∨ s < 2*i := by
  obtain ⟨k, q⟩ := g.2.1 _ a
  have small (p : ℕ) : ∃ v, ∀ s, v ≤ s → ¬ acts f (2*i) p s := by
    by_cases r : ∃ t, k ≤ t ∧ acts f (2*i) p t
    · obtain ⟨t, l, y⟩ := r
      exact ⟨t+1, fun s b w => (q _ _ ((marker_active m w.1).mp w)).asymm
        (l.trans_lt ((counter_spec w.1).2 _ b y))⟩
    · exact ⟨k, fun s l b => r ⟨s, l, b⟩⟩
  obtain ⟨b, c⟩ := collect (b := k) fun t _ => small (fst (f (Nat.pair t (2*i))))
  refine ⟨b, fun s l => or_iff_not_imp_right.mpr fun y z => ?_⟩
  have v : visit f (2*i) (fst (f (Nat.pair s (2*i)))) s := ⟨le_of_not_gt y, rfl⟩
  obtain ⟨t, h, _, u⟩ := (counter_spec v).1
  obtain ⟨w, d, no⟩ := c t (h.trans_lt (q _ _ ((marker_active m v).mp ⟨v, z⟩)))
  rw [u] at no
  exact no s (d.le.trans l) ⟨v, z⟩

theorem infinite_actions (m : TraceSpec e R G f) (g : GrowthSpec R S G) (a : ¬ S i)
    (v : Often (visit f (2*i) p)) : Often (acts f (2*i) p) := by
  intro n
  by_contra no
  obtain ⟨s, u, x⟩ := v n
  obtain ⟨b, l⟩ := g.2.2 _ a (counter f (2*i) p s)
  obtain ⟨t, h, w⟩ := v (max s b)
  have eq := counter_stable (t := t) x (by omega) (fun j k _ y => no ⟨j, u.trans k, y⟩)
  exact no ⟨t, by omega, (marker_active m w).mpr (eq.symm ▸ l _ (by omega))⟩

end OrdinalRecursion.Splitting.Numerical.Inversion
