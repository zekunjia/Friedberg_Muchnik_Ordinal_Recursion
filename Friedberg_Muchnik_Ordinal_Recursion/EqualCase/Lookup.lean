module

public import Friedberg_Muchnik_Ordinal_Recursion.EqualCase.Placement
public import Friedberg_Muchnik_Ordinal_Recursion.OrderType.Enumeration
public import Friedberg_Muchnik_Ordinal_Recursion.Scale.Prefix

namespace OrdinalRecursion.EqualCase

@[expose] public section

open Ordinal Order ZFSet High

universe u
variable {β : Ordinal.{u}} {E F : Obj β → Obj β → Prop}
  {D G L U i r x y : Obj β} {A : Obj β → Prop}

def Hit (L x : Obj β) : Prop :=
  ∃ q, Mem q L ∧ Mem (fst q) x ∧ start (snd q) = x

def Link (L G y x : Obj β) : Prop :=
  ∃ q, Mem q L ∧ snd (snd q) = x ∧ Mem (Eval.pair (fst q) y) G

section BoundedTests

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {l g a b : Γ → Obj β}

theorem bounded_hit (hl : Term v l) (ha : Term v a) :
    Bounded Mem v (fun w => Hit (l w) (a w)) := by
  have q := (Term.last (v := v)).simple
  exact hl.simple.bex (((simple_fst q).mem ha.lift.simple).conj
    ((simple_start (simple_snd q)).eq ha.lift.simple))

theorem bounded_link (hl : Term v l) (hg : Term v g) (hb : Simple v b) (ha : Term v a) :
    Bounded Mem v (fun w => Link (l w) (g w) (b w) (a w)) := by
  have q := (Term.last (v := v)).simple
  exact hl.simple.bex (((simple_snd (simple_snd q)).eq ha.lift.simple).conj
    ((Eval.simple_pair (simple_fst q) hb.lift).mem hg.lift.simple))

end BoundedTests

theorem hit_iff (cd : Cut (projectum β) D) (f : ExactGraph F D L) (m : Mem x D) :
    Hit L x ↔ Mark F x := by
  constructor
  · rintro ⟨q, mq, i, e⟩
    obtain ⟨j, _, r, w, rfl⟩ := (f q).mp mq
    rw [fst_pair] at i
    rw [snd_pair] at e
    exact ⟨j, r, w, i, e⟩
  · rintro ⟨j, r, w, i, e⟩
    refine ⟨_, (f _).mpr ⟨j, trans cd i m, r, w, rfl⟩, ?_⟩
    rw [fst_pair, snd_pair]
    exact ⟨i, e⟩

theorem link_row (f : ExactGraph F D L) (g : ExactGraph E D G)
    (a : Link L G y x) : ∃ i r, Mem i D ∧ F i r ∧ snd r = x ∧ E i y := by
  obtain ⟨q, mq, e, t⟩ := a
  obtain ⟨j, m, r, w, rfl⟩ := (f q).mp mq
  rw [fst_pair] at t
  rw [snd_pair] at e
  exact ⟨j, r, m, w, e, ((Scale.exact_row g).mp t).2⟩

theorem link_of_row (h : IsSuccLimit β) (p : Placement F) (cd : Cut (projectum β) D)
    (f : ExactGraph F D L) (g : ExactGraph E D G)
    (a : F i r) (b : E i y) (m : Mem (snd r) D) : Link L G y (snd r) := by
  have mi : Mem i D := by
    rcases OrderType.compare h (p.domain _ _ a) (p.codes _ _ a) with j | e | j
    · exact trans cd j m
    · rwa [e]
    · exact (p.late i r a j).elim
  refine ⟨_, (f _).mpr ⟨i, mi, r, a, rfl⟩, ?_⟩
  rw [snd_pair, fst_pair]
  exact ⟨rfl, (g _).mpr ⟨i, mi, y, b, rfl⟩⟩

theorem Link.test (p : Placement F) (e : Presentation E)
    (f : ExactGraph F D L) (g : ExactGraph E D G) (l : Link L G y x) :
    Encode E F A x ↔ A y := by
  obtain ⟨i, r, _, a, rfl, b⟩ := link_row f g l
  exact p.code_iff e a b

theorem value_in_graph (l : Link L G y x) : ∃ q, Mem q G ∧ snd q = y := by
  obtain ⟨q, _, _, m⟩ := l
  exact ⟨_, m, snd_pair _ _⟩

theorem support_exists (L G U : Obj β) :
    ∃ W, ∀ y, Mem y W ↔ ∃ x, Mem x U ∧ Link L G y x := by
  let B : Obj β := (RudExpr.overPairs (.var 0) (.sing (.var 0)) : RudExpr 1).evalObj ![G]
  have sub (x y) (l : Link L G y x) : Mem y B := by
    obtain ⟨q, _, _, m⟩ := l
    unfold Mem B
    simp only [RudExpr.evalObj, RudExpr.mem_overPairs, RudExpr.eval_sing, mem_singleton]
    exact ⟨(fst q).val, y.val, m, rfl⟩
  have y := @Term.coord (Obj β) 1 0
  have b := (Term.param U).simple.bex
    (bounded_link (.param L) (.param G) y.lift.simple .last)
  obtain ⟨W, w⟩ := Bounded.separate (p := fun y => ∃ x, Mem x U ∧ Link L G y x) b B
  exact ⟨W, fun y => (w y).trans (and_iff_right_of_imp fun ⟨x, _, l⟩ => sub x y l)⟩

end

end OrdinalRecursion.EqualCase
