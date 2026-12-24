module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.MatchingStages

@[expose] public section

namespace OrdinalRecursion.Splitting.Matched

open Ordinal Order Eval High NativeRun Greedy Tame

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  {X : Obj β → Prop} {E F G : Obj β → Obj β → Prop} {j : Obj β → Obj β}
  {L J s t H q r M A R z k x y : Obj β}

theorem edge_of_match (g : GraphOf h l H L J A) (m : Choice h l A R M)
    (w : Mem (pair k x) M) :
    ¬ Used H k ∧ ∃ q, Mem q J ∧ k = fst q ∧
      ∃ z, Mem z L ∧ Mem (snd z) (fst (snd q)) ∧ x = fst z := by
  obtain ⟨_, q, u, a, z, t, b, eq⟩ := (g _).mp (m.subset h l w)
  obtain ⟨rfl, rfl⟩ := pair_eq.mp eq
  exact ⟨a, q, u, rfl, z, t, b, rfl⟩

def Win (F G : Obj β → Obj β → Prop) (k x : Obj β) :=
  ∃ s M, Chosen h l F G s M ∧ Mem (pair k x) M

theorem Data.win_native (d : Data X j E F G) : Native2 Mem (Win h l F G) := by
  have t (i : Fin 2) := (@Term.coord (Obj β) 2 i).lift.lift.simple
  have s := (Term.last (v := coords (α := Obj β) 2)).lift
  exact (((d.chosen_native h l).apply s .last).conj
    (.matrix ((simple_pair (t 0) (t 1)).mem Term.last.simple))).ex.ex

theorem Data.used (d : Data X j E F G)
    (v : Valid (Update h l F G) (ops h).empty s H) (a : Used H k) :
    ∃ y, Win h l F G k y := by
  obtain ⟨w, u, e, me, rfl⟩ := a
  obtain ⟨t, _, M, n, rfl⟩ := (v.exact (d.single h l) _).mp u
  rw [snd_pair] at me
  have n' := n
  obtain ⟨B, _, L, J, A, R, _, _, g, m⟩ := n'
  obtain ⟨_, q, _, _, z, _, _, rfl⟩ := (g _).mp (m.subset h l me)
  rw [fst_pair]
  exact ⟨_, t, M, n, me⟩

theorem Data.unique (d : Data X j E F G)
    (u : Win h l F G k x) (v : Win h l F G k y) : x = y := by
  obtain ⟨s, B, a, r⟩ := u
  obtain ⟨t, C, b, p⟩ := v
  have a' := a
  have b' := b
  obtain ⟨H, f, L, J, A, R, _, _, g, m⟩ := a'
  obtain ⟨I, u, T, K, W, Q, _, _, c, n⟩ := b'
  rcases compare f.2.1 u.2.1 with lt | rfl | gt
  · refine ((edge_of_match h l c n p).1 ⟨pair s B,
      (u.exact (d.single h l) _).mpr ⟨_, lt, _, a, rfl⟩, pair k x, ?_, fst_pair _ _⟩).elim
    rw [snd_pair]
    exact r
  · obtain rfl := Value.unique (d.single h l) a b
    exact (independent h l (g.edges h l) m r p (.inl rfl)).2
  · refine ((edge_of_match h l g m r).1 ⟨pair t C,
      (f.exact (d.single h l) _).mpr ⟨_, gt, _, b, rfl⟩, pair k y, ?_, fst_pair _ _⟩).elim
    rw [snd_pair]
    exact p

theorem Data.loses (d : Data X j E F G)
    (j' : G s J) (f : Fresh F s L) (mq : Mem q J)
    (mz : Mem z L) (b : Mem (snd z) (fst (snd q)))
    (no : ∀ y, ¬ Win h l F G (fst q) y) :
    ∃ r, Mem r (fst q) ∧ Win h l F G r (fst z) := by
  have hs := d.requests.domain _ _ j'
  obtain ⟨M, n, _⟩ := d.chosen_total h l _ hs
  have n' := n
  obtain ⟨H, v, L', J', A, R, a, c, g, m⟩ := n'
  obtain rfl := (d.input.fresh_total h _ hs).unique f a
  obtain rfl := (d.requests.total _ hs).unique j' c
  have unused : ¬ Used H (fst q) := by
    intro u
    obtain ⟨y, w⟩ := d.used h l v u
    exact no y w
  have ez : Cut (projectum β) (fst z) := (d.fresh f mz).2.1.symm ▸ d.cut _
  have e : Mem (pair (fst q) (fst z)) A :=
    (g _).mpr ⟨productObj_iff.mpr ⟨_, _, rfl, (d.bound j' mq).1, ez⟩,
      q, mq, unused, z, mz, b, rfl⟩
  obtain ⟨r, a, p⟩ := unmatched h l (g.edges h l) m e (fun y p => no y ⟨_, _, n, p⟩)
  exact ⟨r, a, s, M, n, p⟩

end OrdinalRecursion.Splitting.Matched
