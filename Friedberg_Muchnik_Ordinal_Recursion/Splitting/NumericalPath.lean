module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalGrowth

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical.Inversion

open Ordinal Order
open scoped Classical Computability

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {R S J : ℕ → Prop} {e : Enumeration h}
  {f : Trace} {G : Growth} {s d p k t a b i j : ℕ}

theorem jump_decide (j : Jump R J) (u : D S J) {P : ℕ → ℕ → Prop}
    (a : D R (fun n => P (fst n) (snd n))) :
    D S (fun n => ∃ t, P n t) :=
  (j.complete _ (some_ce (p := P) a)).trans u

theorem pick (j : Jump R J) (u : D S J) {P : ℕ → ℕ → Prop}
    (a : D R (fun n => P (fst n) (snd n))) :
    ∃ g, Total S g ∧ ∀ n, (∃ t, P n t) → P n (g n) := by
  let p := fun n t => (¬ ∃ w, P n w) ∨ P n t
  have l : D S (fun n => p (fst n) (snd n)) :=
    either (comp (neg (jump_decide j u (P := P) a)) Total.left) (a.trans (j.above.trans u))
  have r (n) : ∃ t, p n t := by
    by_cases b : ∃ t, P n t
    · exact ⟨_, .inr b.choose_spec⟩
    · exact ⟨0, .inl b⟩
  exact ⟨_, minimum (p := p) l r, fun n k => (@Nat.find_spec (p n) (fun _ => Classical.propDecidable _) (r n)).resolve_left (not_not.mpr k)⟩

def active (f : Trace) (i t : ℕ) := 2*i ≤ t ∧ token f (2*i) t = 0

theorem settling (m : TraceSpec e R G f) (g : GrowthSpec R S G)
    (j : Jump R J) (u : D S J) :
    ∃ z, Total S z ∧ ∀ i, S i → ∀ t, z i ≤ t → ¬ active f i t := by
  let p := fun n t => snd n ≤ t ∧ active f (fst n) t
  have a : D R (fun n => p (fst n) (snd n)) := by
    have i := mul (constant 2) (first Total.left (R := R))
    exact both (le (second Total.left) Total.right) (both (le i Total.right)
      (eq (second (m.1.comp (Total.right.pair i))) (constant 0)))
  let q := fun i b => ¬ S i ∨ ¬ ∃ t, p (Nat.pair i b) t
  have b : D S (fun n => q (fst n) (snd n)) := by
    simp only [q, at_pair]
    exact either (neg (comp TuringReducible.rfl Total.left)) (neg (jump_decide j u (P := p) a))
  have y (i : ℕ) : ∃ b, q i b := by
    by_cases x : S i
    · obtain ⟨z, s⟩ := finite_actions m g x
      refine ⟨z, .inr ?_⟩
      simp only [p, fst, snd, Nat.unpair_pair]
      rintro ⟨t, l, v, k⟩
      exact (s t l).elim (fun w => w k) (not_lt.mpr v)
    · exact ⟨0, .inl x⟩
  refine ⟨_, minimum (p := q) b y, fun i x t l r => ?_⟩
  exact (@Nat.find_spec (q i) (fun _ => Classical.propDecidable _) (y i)).resolve_left (not_not.mpr x)
    ⟨t, by simpa only [p, fst, snd, Nat.unpair_pair] using And.intro l r⟩

def Next (f : Trace) (d p k : ℕ) := Often (fun t => visit f d p t ∧ token f d t = k)

theorem yes_test (m : TraceSpec e R G f) (v : Often (visit f (2*i+1) p))
    (a : ∃ t, acts f (2*i+1) p t) : Next f (2*i+1) p 0 := by
  intro n
  obtain ⟨s, y⟩ := a
  obtain ⟨t, b, w⟩ := v (max (s+1) n)
  exact ⟨t, by omega, w, (test m w).mpr (.inl ⟨s, by omega, y⟩)⟩

theorem no_test (m : TraceSpec e R G f) (v : Often (visit f (2*i+1) p))
    (a : ¬ ∃ t, acts f (2*i+1) p t) : Next f (2*i+1) p 1 := by
  intro n
  obtain ⟨s, b, w⟩ := v n
  refine ⟨s, b, w, ?_⟩
  have k : token f (2*i+1) s ≠ 0 := fun y => a ⟨s, w, y⟩
  have q := (visit_iff m).mp w
  have l := mt (test m w).mpr k
  unfold token
  rw [step_eq m q.1]
  simp only [snd, Nat.unpair_pair, q.2, ite_eq_right l, ite_eq_right
    (show 2*i + 1 ≠ 2*((2*i+1)/2) by omega)]

theorem settled_next (m : TraceSpec e R G f) (v : Often (visit f (2*i) p))
    (w : visit f (2*i) p s) (l : ∀ t, s ≤ t → ¬ active f i t) :
    Next f (2*i) p (token f (2*i) s) := by
  have no (t) (a : s ≤ t) : ¬ acts f (2*i) p t := fun y => l t a ⟨y.1.1, y.2⟩
  intro n
  obtain ⟨t, b, u⟩ := v (max s n)
  have h₀ := mt (marker_active m w).mpr (no s le_rfl)
  have h₁ := mt (marker_active m u).mpr (no t (by omega))
  exact ⟨t, by omega, u, by rw [marker m w, marker m u, ite_eq_right h₀, ite_eq_right h₁,
    counter_stable w (show s ≤ t by omega) (fun i h _ => no i h)]⟩

theorem select (m : TraceSpec e R G f) (g : GrowthSpec R S G)
    (j : Jump R J) (u : D S J) :
    ∃ z, Total S z ∧ ∀ d p, Often (visit f d p) → Next f d p (z (Nat.pair d p)) := by
  obtain ⟨B, y, endtime⟩ := settling m g j u
  let L := fun n t => snd n ≤ t ∧ visit f (fst (fst n)) (snd (fst n)) t
  have k : ComputedTrace R (fun _ => f) := fun _ => m.1.comp
  have l : D R (fun n => L (fst n) (snd n)) :=
    both (le (second Total.left) Total.right) (visit_d k
      (first (first Total.left)) (second (first Total.left)) Total.right)
  obtain ⟨T, v, ok⟩ := pick j u (P := L) l
  have a := jump_decide j u (P := fun n => acts f (fst n) (snd n))
    (acts_d k (first Total.left) (second Total.left) Total.right)
  let selectP := fun n => if S (fst n / 2) then
    token f (fst n) (T (Nat.pair n (B (fst n / 2)))) else 0
  let selectN := fun n => if ∃ t, acts f (fst n) (snd n) t then 0 else 1
  have s : Total S selectP := branch (comp TuringReducible.rfl (half Total.left))
    (second ((lift m.1 (j.above.trans u)).comp
      ((v.comp (Total.id.pair (y.comp (half Total.left)))).pair Total.left))) (constant 0)
  have r : Total S selectN := branch a (constant 0) (constant 1)
  refine ⟨_, branch (eq Total.left (mul (constant 2) (half Total.left))) s r, fun d p h => ?_⟩
  simp only [Nat.unpair_pair]
  by_cases z : d = 2*(d/2)
  · rw [ite_eq_left z]
    obtain ⟨i, rfl⟩ : ∃ i, d = 2*i := ⟨_, z⟩
    simp only [selectP, fst, Nat.unpair_pair, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    by_cases t : S i
    · rw [ite_eq_left t]
      obtain ⟨w, b, x⟩ := h (B i)
      have o := ok (Nat.pair (Nat.pair (2*i) p) (B i))
        ⟨w, by simpa only [L, fst, snd, Nat.unpair_pair] using And.intro b x⟩
      simp only [L, fst, snd, Nat.unpair_pair] at o
      exact settled_next m h o.2 fun a r => endtime _ t a (o.1.trans r)
    · rw [ite_eq_right t]
      exact infinite_actions m g t h
  · rw [ite_eq_right z]
    obtain ⟨i, rfl⟩ : ∃ i, d = 2*i+1 := ⟨d / 2, by omega⟩
    simp only [selectN, fst, snd, Nat.unpair_pair]
    split
    · next t => exact yes_test m h t
    · next t => exact no_test m h t

theorem path (m : TraceSpec e R G f) (g : GrowthSpec R S G)
    (j : Jump R J) (u : D S J) :
    ∃ z, Total S z ∧ z 0 = 0 ∧ (∀ i, fst (z (i+1)) = z i) ∧
      ∀ i, Often (visit f i (z i)) := by
  obtain ⟨r, a, b⟩ := select m g j u
  let z : ℕ → ℕ := Nat.rec 0 (fun d p => Nat.pair p (r (Nat.pair d p)))
  have k (i) : z (i+1) = Nat.pair (z i) (r (Nat.pair i (z i))) := rfl
  have t : Total S z := iteration (s := fun _ d p => Nat.pair p (r (Nat.pair d p)))
    (constant 0) (fun _ x y => y.pair (a.comp (x.pair y))) Total.id
  refine ⟨z, t, rfl, fun i => by simp [k, fst], ?_⟩
  intro i
  induction i with
  | zero => exact fun n => ⟨n, le_rfl, (visit_iff m).mpr ⟨Nat.zero_le _, rfl⟩⟩
  | succ i ih =>
    intro n
    obtain ⟨s, p, v, l⟩ := b i (z i) ih (max (i+1) n)
    exact ⟨s, by omega, by rw [k, ← l]; exact successor m v (by omega)⟩

end OrdinalRecursion.Splitting.Numerical.Inversion
