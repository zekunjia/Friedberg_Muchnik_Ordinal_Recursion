module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityOmissions
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityBounds

@[expose] public section

namespace OrdinalRecursion.Splitting.LowPriority.Setup

open Ordinal Order High Decision Single Addresses Eval Schedule Approximation Splitting.Priority
open Splitting.Priority.Run (request)

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {low : sigmaOneCof β < projectum β}
  (d : Setup h low) {a b c l u : StrictCofinalityIndex β}
  {k j y t U P : Obj β}

noncomputable def input (h : IsSuccLimit β) (l : StrictCofinalityIndex β) (j V : Obj β) :=
  pair (pair (obj h l) j) V

theorem trigger {p w V : Obj β} (e : d.B.J j p) (en : d.Enabled (obj h l) j)
    (v : ∀ t ≥ b, Epoch h (d.H t) (obj h l) V)
    (bit : Bit h (fst p)) (pos : positive (d.A (fst p)) U)
    (z : ∀ t ≥ b, Check h low d.E (d.G t) p (input h l j V) U w) :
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
  have ready : Ready h low d.E (d.G k) (d.H k) p Y U w := by
    refine ⟨?_, ?_, seen,bit,z k bk⟩
    · simp only [Y, input, fst_pair, snd_pair]
    · rw [key, show snd Y = V from snd_pair _ _]
      exact v k bk
  have q := d.at_request s (key.symm ▸ c) (key.symm ▸ f k (u.trans rk))
  obtain ⟨_, act⟩ := q.resolve_left fun e => e.1 (key.symm ▸ g k rk)
  obtain ⟨_, _, d'⟩ := act.resolve_right fun a => a.1 ⟨pass, ready⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,r⟩ := d'.resolve_right fun u => d.force u.2 u.1 pos
  have d' := (d.data_eq k).trans r.top
  refine ⟨k, ⟨?_, ?_⟩, ?_⟩
  · rw [Active, d']; exact pair_not_empty h _ _
  · rw [d', event, snd_pair]; exact pair_not_empty h _ _
  · rw [d', event, fst_pair]

def Quiet (h : IsSuccLimit β) (H k : Obj β) :=
  ¬ ∃ z, Mem z H ∧ RealAction h z ∧ loc z = k

theorem quiet (e : d.B.J j (pair (oneObj h) (pair (zeroObj h) P)))
    (p : positive (diagonal h) P) (l a : StrictCofinalityIndex β) :
    Quiet h (d.H a) (pair (obj h l) j) := by
  rintro ⟨z, v, u, y⟩
  obtain ⟨t, _, rfl⟩ := d.read v
  obtain ⟨_, _, w, c, f, _⟩ := d.action u
  rw [y, snd_pair] at c
  obtain rfl := d.B.listed.single _ _ _ c e
  have k := f.2.2.2.2
  simp only [Check, fst_pair, snd_pair, ne_eq, not_true_eq_false, false_and, or_false,
    true_and] at k
  exact k.2.2 (p w k.2.1)

theorem fire_of_false (e : d.B.J j (pair (oneObj h) (pair (zeroObj h) P)))
    (en : d.Enabled (obj h l) j) (no : ¬ positive (diagonal h) P) :
    ∃ t, RealAction h (d.row t) ∧ loc (d.row t) = pair (obj h l) j := by
  unfold positive at no
  push Not at no
  obtain ⟨x, m, bad⟩ := no
  obtain ⟨b, V, _, v⟩ := d.steady l ((cut_point h _).mp en.1)
  obtain ⟨a,q,y⟩ := d.trigger (U := zeroObj h) (w := x) e en v
    (.inr (fst_pair _ _)) (fun y m => (mem_not_zero h y m).elim) (fun _ _ =>
      .inl (by simp only [fst_pair,snd_pair]; exact ⟨trivial,trivial,m,bad⟩))
  exact ⟨a,q,by rw [loc,y,input,fst_pair]⟩

def sides (i : Bool) := d.A (boolObj h i)

end OrdinalRecursion.Splitting.LowPriority.Setup
