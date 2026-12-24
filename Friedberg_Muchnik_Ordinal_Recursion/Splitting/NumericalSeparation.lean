module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalGrowth

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical.Inversion

open Ordinal Order
open scoped Classical Computability

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {R : ℕ → Prop} {e : Enumeration h}
  {f : Trace} {G : Growth} {s d p k t a b i j : ℕ}

def node (f : Trace) (d s : ℕ) := fst (f (Nat.pair s d))

theorem own (u : d ≤ s) : visit f d (node f d s) s := ⟨u, rfl⟩

theorem parent (m : TraceSpec e R G f) (u : d < s) :
    node f d s = fst (node f (d+1) s) ∧ token f d s = snd (node f (d+1) s) :=
  let v := predecessor m (own u)
  ⟨v.1.2, v.2⟩

theorem lower (m : TraceSpec e R G f) (u : d ≤ s) (v : d ≤ t)
    (a : node f d s = node f d t) (b : i ≤ d) : node f i s = node f i t := by
  induction d with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact a
  | succ d ih =>
    rcases b.eq_or_lt with rfl | k
    · exact a
    exact ih (by omega) (by omega) (by rw [(parent m u).1, a, ← (parent m v).1]) (by omega)

theorem lower_often (m : TraceSpec e R G f) (u : d ≤ s) (v : Often (visit f d (node f d s)))
    (a : i ≤ d) : Often (visit f i (node f i s)) := by
  intro n
  obtain ⟨t, b, w⟩ := v n
  exact ⟨t, b, a.trans w.1, lower m w.1 u w.2 a⟩

theorem repeat_token (m : TraceSpec e R G f) (u : i < s)
    (v : Often (visit f (i+1) (node f (i+1) s))) (b : ℕ) :
    ∃ t, b ≤ t ∧ visit f i (node f i s) t ∧ token f i t = token f i s := by
  obtain ⟨t, l, w⟩ := v b
  obtain ⟨q, r⟩ := predecessor m w
  exact ⟨t, l, by rw [(parent m u).1]; exact q, r.trans (parent m u).2.symm⟩

theorem marker_between (m : TraceSpec e R G f)
    (va : visit f (2*i) p a) (vt : visit f (2*i) p t)
    (b : a < s) (c : s < t) (k : token f (2*i) a = token f (2*i) t)
    (v : acts f (2*i) p s) : token f (2*i) a = 0 := by
  have l := (counter_spec vt).2 s c v
  have r : counter f (2*i) p a ≤ a :=
    Nat.find_min' _ (show threshold f (2*i) p a a from .inl rfl)
  rw [marker m va, marker m vt] at k
  rw [marker m va]
  by_cases w : G i (counter f (2*i) p a) a
  · exact ite_eq_left w
  · rw [ite_eq_right w] at k
    split at k <;> omega

theorem stable_token (m : TraceSpec e R G f)
    (u : d < s) (v : Often (visit f (d+1) (node f (d+1) s)))
    (b : s < t) (a : acts f d (node f d s) t) : token f d s = 0 := by
  obtain ⟨w, l, y, q⟩ := repeat_token m u v (t+1)
  rcases show (∃ i, d = 2*i) ∨ (∃ i, d = 2*i+1) from
      (by by_cases h : d = 2*(d/2); exact .inl ⟨_, h⟩; exact .inr ⟨d/2, by omega⟩)
    with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact marker_between m (own u.le) y b l q.symm a
  · exact q.symm.trans ((test m y).mpr (.inl ⟨_, l, a⟩))

theorem crossed_token (m : TraceSpec e R G f)
    (u : d < s) (v : Often (visit f (d+1) (node f (d+1) s)))
    (va : visit f d (node f d s) a) (vt : visit f d (node f d s) t)
    (b : a < s) (c : s < t) (k : token f d a = token f d t) :
    token f d a = token f d s := by
  by_cases z : token f d a = 0
  · exact z.trans (stable_token m u v c ⟨vt, k.symm.trans z⟩).symm
  rcases show (∃ i, d = 2*i) ∨ (∃ i, d = 2*i+1) from
      (by by_cases h : d = 2*(d/2); exact .inl ⟨_, h⟩; exact .inr ⟨d/2, by omega⟩)
    with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have no (j) (x : a ≤ j) (y : j < t) : ¬ acts f (2*i) (node f (2*i) s) j := by
      rcases x.eq_or_lt with rfl | x
      · exact fun h => z h.2
      · exact fun h => z (marker_between m va vt x y k h)
    have g := mt (marker_active m va).mpr (fun h => z h.2)
    have vs := own (f := f) u.le
    have h := mt (marker_active m vs).mpr (no _ b.le c)
    rw [marker m va, marker m vs, ite_eq_right g, ite_eq_right h,
      counter_stable va b.le (fun j x y => no j x (y.trans c))]
  · have h : token f (2*i+1) s ≠ 0 := fun y => z
      (k.trans ((test m vt).mpr (.inl ⟨_, c, own u.le, y⟩)))
    have one (t) (v : visit f (2*i+1) (node f (2*i+1) s) t) (q : token f (2*i+1) t ≠ 0) :
        token f (2*i+1) t = 1 := by
      have j := (visit_iff m).mp v
      unfold token
      rw [step_eq m j.1]
      simp only [snd, Nat.unpair_pair, j.2, ite_eq_right (mt (test m v).mpr q), ite_eq_right
        (show 2*i + 1 ≠ 2*((2*i+1)/2) by omega)]
    exact (one _ va z).trans (one _ (own u.le) h).symm

theorem crossing (m : TraceSpec e R G f)
    (u : d ≤ s) (v : Often (visit f d (node f d s)))
    (b : a < s) (c : s < t) (l : d ≤ a)
    (k : node f d a = node f d t) : node f d a = node f d s := by
  induction d with
  | zero =>
    have root (t : ℕ) : node f 0 t = 0 := ((visit_iff m).mpr ⟨Nat.zero_le _, rfl⟩).2
    rw [root, root]
  | succ d ih =>
    have w : node f d a = node f d t := lower m l (by omega) k (by omega)
    have g := ih (by omega) (lower_often m u v (by omega)) (by omega) w
    have z : token f d a = token f d t := by
      rw [(parent m l).2, k, ← (parent m (u.trans c.le)).2]
    have y := crossed_token m u v ⟨by omega, g⟩ ⟨by omega, w.symm.trans g⟩ b c z
    rw [(parent m l).2, (parent m u).2] at y
    rw [(parent m l).1, (parent m u).1] at g
    exact Nat.pairEquiv.symm.injective (Prod.ext g y)

theorem permanence (m : TraceSpec e R G f)
    (u : 2*i+1 ≤ s) (v : Often (visit f (2*i+1) (node f (2*i+1) s)))
    (l : token f (2*i+1) s = 0) (x : ¬ stopped f (2*i+1) (node f (2*i+1) s) s)
    (b : j < s) (g : target f j) : seen f (Nat.pair s (2*i+1)) j := by
  obtain ⟨t, r⟩ := g
  have c := r
  dsimp only [enter] at c
  obtain ⟨d, y, w, a, ha, z⟩ := c
  have k : snd j ≤ j := by simpa only [at_pair] using Nat.right_le_pair (fst j) (snd j)
  have al : a < s := by omega
  have early (lt : t < s) : seen f (Nat.pair s (2*i+1)) j :=
    ⟨t, by simp [fst, lt.le], pair_earlier d lt u, r⟩
  rcases lt_or_ge t s with t₀ | t₀
  · exact early t₀
  rcases lt_or_ge (2 * fst j) (2*i+1) with m₀ | m₀
  · rcases t₀.eq_or_lt with rfl | lt
    · exact ⟨s, by simp [fst], Nat.pair_lt_pair_right _ m₀, r⟩
    have a₀ := crossing m (m₀.le.trans u) (lower_often m u v m₀.le) al lt z.1 z.2
    have v₀ : visit f (2 * fst j) (node f (2 * fst j) s) t :=
      ⟨d, (show node f _ a = node f _ t from z.2).symm.trans a₀⟩
    have w₀ := stable_token m (m₀.trans_le u) (lower_often m u v m₀) lt ⟨v₀, y⟩
    exact ⟨s, by simp [fst], Nat.pair_lt_pair_right _ m₀,
      m₀.le.trans u, w₀, k.trans b.le, a, ha, z.1, a₀⟩
  · have l₀ : 2*i+1 < 2 * fst j := by omega
    have va := z.1
    have agree := lower m va d z.2 l₀.le
    have ah : node f (2*i+1) a = node f (2*i+1) s := t₀.eq_or_lt.elim
      (fun eq => eq.symm ▸ agree) (fun lt => crossing m u v al lt (l₀.le.trans va) agree)
    have tx : token f (2*i+1) a = token f (2*i+1) t := by
      have eq := lower m va d z.2 l₀
      rw [(parent m (l₀.trans_le va)).2, eq, ← (parent m (l₀.trans_le d)).2]
    have st : token f (2*i+1) t = 0 := t₀.eq_or_lt.elim (fun z => z ▸ l) fun lt =>
      (test m (show visit f (2*i+1) (node f (2*i+1) s) t from
        ⟨by omega, agree.symm.trans ah⟩)).mpr (.inl ⟨_, lt, own u, l⟩)
    exact (x ⟨a, al, ⟨by omega, ah⟩, tx.trans st⟩).elim

end OrdinalRecursion.Splitting.Numerical.Inversion
