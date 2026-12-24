module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ReportForecast
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ReportNames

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

variable {h : IsSuccLimit β} {L : Ballot h} {ℓ : Obj β → Obj β} {J : HighDisplay h}
  {H P Q R B Y r j k : Obj β}

namespace Run

variable {W : Obj β} (d : Run h W) {n m₀ u v₀ o : StrictCofinalityIndex β} {b : Obj β} {i : Bool}

structure Good (i : Bool) (b : Obj β) : Prop where
  valid : d.L.Valid b
  side : d.L.Side i b
  votes : ∀ n, d.L.Turn b (obj h n) → ∀ a, Mem a (d.L.pred b) → (d.L.Vote b a (obj h n) ↔ Mem a (d.T n))
  harms : ∀ n, d.L.Turn b (obj h n) → ∀ r, Mem r (d.L.pred b) →
    (d.L.Harm b r (obj h n) ↔ ∃ u ≥ n, d.Loss i u r)

theorem good (i : Bool) (e : Obj β) : ∃ b, d.Good i b ∧ d.J.J (d.L.key b) e := by
  obtain ⟨j, t⟩ := d.J.list.onto e
  obtain ⟨b, v, g, l, p⟩ := d.complete.correct_diag i j (d.J.list.domain _ _ t) _ _ _
    d.strict_vote (d.strict_harm i) d.fault_strict d.permitted (d.harm_code i) (d.forecast i)
  exact ⟨b, ⟨v, g, fun n l _ m => (p _ _ m (obj_cut h n) l).1.trans d.voted,
    fun n l _ m => (p _ _ m (obj_cut h n) l).2.trans d.harmed⟩, l.symm ▸ t⟩

theorem safe (c : d.Good i b) (turn : d.L.Turn b (obj h n)) (p : positive (d.oracle i) U) (q : ¬ Mem b (d.T n)) :
    Safe d.L W i (obj h n) (d.H n) (d.D n) b U m := by
  intro a y z
  have t (u) (g : d.Loss i u (fst m)) : False := d.heavy p z (d.permanent y a.1 _) g
  refine ⟨fun l e => ?_, fun l => d.L.safe a.2.1 l c.side (c.votes _ turn) q ?_⟩
  · obtain ⟨u, _, g⟩ := (c.harms _ turn _ l).mp e
    exact t _ g
  · exact fun m => t n (d.damage a m)

theorem light_of_vote (c : d.Good i b) (turn : d.L.Turn b (obj h n)) (s : Safe d.L W i (obj h n) (d.H n) (d.D n) b U m)
    (q : Mem b (d.T n)) (m₁ : Mem (fst m) (d.D n)) (g : d.Loss i u (fst m)) (l : n ≤ u)
    (k : Known (d.H n) m) : Light W m U := by
  by_contra z
  have a := d.earlier_live g m₁ l
  obtain ⟨p, v⟩ := s a k z
  rcases d.L.compare _ _ a.2.1 c.valid with e | e | e
  · exact p e ((c.harms _ turn _ e).mpr ⟨_, l, g⟩)
  · exact (d.L.exclusive _ _ c.side).1 (e ▸ a.2.2.1)
  obtain ⟨r, t⟩ := d.L.protects a.2.1 e c.side (c.votes _ turn) q (v e)
  exact d.other m₁ g l r t

theorem prior (p : positive (d.oracle i) U) (n : StrictCofinalityIndex β) :
    Prior h W d.ℓ i (d.H n) U := by
  intro z m x t v
  obtain ⟨u, l, rfl⟩ := d.read m
  rw [time, inc_obj, d.prefix_eq ((next_le h _ _).mpr l)] at v ⊢
  have b : Withdraw h d.R i (fst x) (d.stamp u) :=
    d.cancel.mpr ⟨u, rfl, v⟩
  obtain ⟨a, k, rfl, _, y⟩ := p x t
  rw [fst_pair] at b
  rw [fst_pair, snd_pair]
  have q := y _ b
  rw [masks_eq] at q
  exact q

theorem retained (c : d.Good i b) (turn : d.L.Turn b (obj h n)) (q : Mem b (d.T n)) (a : Mem U (d.D n))
    (w : Mask W U) (p : Prior h W d.ℓ i (d.H n) U)
    (s : ∀ x, Mem x U → Safe d.L W i (obj h n) (d.H n) (d.D n) b U (fst x)) :
    positive (d.oracle i) U := by
  intro x m
  obtain ⟨e, mw⟩ := w x m
  refine ⟨_, _, e, mw, fun t v => ?_⟩
  obtain ⟨u, rfl, g, k⟩ := d.cancel.mp v
  rw [masks_eq]
  rcases lt_or_ge u n with l | l
  · have z := p _ (d.present l) x m
    rw [time, inc_obj, d.prefix_eq ((next_le h _ _).mpr l)] at z
    exact z ⟨g, k⟩
  have m' : RowAt U (fst x) (snd x) := by rw [RowAt, ← e]; exact m
  have y := d.present_name l k a m'
  have y' := (d.known (m := fst x) (n := n)).mpr fun v t =>
    d.known.mp k v (t.trans (l.trans_lt (next_gt h _)))
  have z := d.light_of_vote c turn (s x m) q y g l y'
  exact .inr ((mem_slice h).mpr ⟨mw, U, d.mono l _ a, z, m'⟩)

end Run
end Report
end OrdinalRecursion.Splitting
