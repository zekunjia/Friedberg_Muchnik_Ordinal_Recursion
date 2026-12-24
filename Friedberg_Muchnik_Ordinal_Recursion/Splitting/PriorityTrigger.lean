module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PriorityOmissions

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Priority

open High Eval Decision Schedule Approximation

variable (h : IsSuccLimit β) {R E : Obj β → Obj β → Prop} {ℓ : Obj β → Obj β}
  {i j k m n s t q r x y z P U H G : Obj β}

namespace Run

variable {h : IsSuccLimit β} {W : Obj β} (d : Run h W)
  {a b c l u : StrictCofinalityIndex β}

def Enabled (k j : Obj β) :=
  Cut (tau β) k ∧ ∃ y, Mem j y ∧ ∃ b : StrictCofinalityIndex β, ∀ a ≥ b, d.B.F k (obj h a) y

theorem assign (p : Obj β) :
    ∃ l : StrictCofinalityIndex β, ∃ j, d.B.J j p ∧ d.Enabled (obj h l) j := by
  obtain ⟨j, u⟩ := d.B.listed.onto p
  obtain ⟨k, c, y⟩ := d.B.large _ (d.B.listed.domain _ _ u)
  obtain ⟨l, rfl⟩ := of_cut h (show Cut (kappa β) k from
    toZFSet_subset_toZFSet_iff.mpr (Approximation.bound h) c)
  exact ⟨l, j, u, c, y⟩

theorem enabled_of_no_kill (m : Cut (tau β) (obj h l))
    (c : Current h (d.H a) (obj h l) y) (u : Mem j y)
    (no : ¬ ∃ t, d.Kills l a t) : d.Enabled (obj h l) j := by
  obtain ⟨x, _, b, f⟩ := d.B.stable _ m
  obtain ⟨r, _, g⟩ := d.current_stable m f
  have e : Current h (d.H (max r a)) (obj h l) y :=
    d.current_later c (le_max_right _ _) fun t le _ p =>
      no ⟨t, le, l, le_rfl, p.1, p.2.2⟩
  exact ⟨m, x, d.current_unique e (g _ (le_max_left _ _)) ▸ u, b, f⟩

noncomputable def input (h : IsSuccLimit β) (l : StrictCofinalityIndex β) (j V : Obj β) :=
  pair (pair (obj h l) j) V

theorem trigger {p w V : Obj β} (e : d.B.J j p) (en : d.Enabled (obj h l) j)
    (v : ∀ t ≥ b, Version h (d.H t) (obj h l) V)
    (z : ∀ t ≥ b, Check h W d.ℓ (obj h t) (d.H t) p (input h l j V) U w) :
    ∃ t, RealAction h (d.row t) ∧ fst (data (d.row t)) = input h l j V := by
  let Y := input h l j V
  obtain ⟨c, y, m, a, f⟩ := en
  obtain ⟨r, u, g⟩ := d.current_stable c f
  obtain ⟨x, n⟩ := (d.B.test j p).mp e
  obtain ⟨i, s, t⟩ := d.list.often (request Y p x U w) _ (obj_cut h (max r b))
  obtain ⟨k, rfl⟩ := of_cut h (d.list.lists.domain _ _ s)
  obtain ⟨rk, bk⟩ := max_le_iff.mp ((obj_mem h _ _).mp t).le
  by_cases seen : Named h (d.H k) Y
  · obtain ⟨q, a, hit⟩ := seen
    obtain ⟨t, _, rfl⟩ := d.read a
    exact ⟨t, hit⟩
  have key : fst (fst Y) = obj h l := by simp only [Y, input, fst_pair]
  have pass : Permit h d.B y Y p x := by
    simp only [Permit, Y, input, fst_pair, snd_pair]
    exact ⟨trivial, m, n⟩
  have ready : Ready h W d.ℓ (obj h k) (d.H k) p Y U w := by
    refine ⟨?_, ?_, seen, z k bk⟩
    · simp only [Y, input, fst_pair, snd_pair]
    · rw [key, show snd Y = V from snd_pair _ _]
      exact v k bk
  have q := d.at_request s (key.symm ▸ c) (key.symm ▸ f k (u.trans rk))
  obtain ⟨_, act⟩ := q.resolve_left fun e => e.1 (key.symm ▸ g k rk)
  obtain ⟨_, _, d'⟩ := act.resolve_right fun a => a.1 ⟨pass, ready⟩
  refine ⟨k, ⟨?_, ?_⟩, ?_⟩
  · rw [Active, d']; exact pair_not_empty h _ _
  · rw [d', event, snd_pair]; exact pair_not_empty h _ _
  · rw [d', event, fst_pair]

end Run
end Priority
end OrdinalRecursion.Splitting
