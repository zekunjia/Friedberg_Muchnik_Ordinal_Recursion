module

public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Native

@[expose] public section

namespace OrdinalRecursion.HighOrdinal

universe u

open High (fst snd fst_pair snd_pair simple_fst simple_snd simple_field)
open Ordinal

open Balanced renaming isLimit → limit

variable {β : Ordinal.{u}} [Balanced β] {p : Predicate β} {hp : Checked p}
  {n m b N : CofinalityIndex β} {d : Obj β}

def Quiet (hp : Checked p) (b N : CofinalityIndex β) : Prop :=
  ∀ n ≥ N, ∀ r, Fires hp n r → b < place r

def Least (hp : Checked p) (b N : CofinalityIndex β) : Prop :=
  Quiet hp b N ∧ ∀ i < N, ¬ Quiet hp b i

theorem Quiet.earlier (q : Quiet hp b N) (h : Mem d (run hp n)) (e : place d ≤ b) :
    Mem d (run hp N) := by
  obtain ⟨s, _, g⟩ := previous h
  exact g.later (lt_of_not_ge fun u => e.not_gt (q s u d g))

theorem least_unique {M : CofinalityIndex β} (a : Least hp b N) (g : Least hp b M) : N = M :=
  le_antisymm (le_of_not_gt fun t => a.2 M t g.1) (le_of_not_gt fun t => g.2 N t a.1)

theorem key_le (f : Fires hp n d) : ¬ Mem (number b) (High.field 0 d) ↔ place d ≤ b := by
  have e : High.field 0 d = number (place d) := f.valid.key_eq
  rw [e, number_mem, not_lt]

def LaterAction (p : Predicate β) (q T : Obj β) : Prop :=
  ∃ t F, Action p t F ∧ ¬ Mem t T ∧ ∃ d, Mem d F ∧ ¬ Mem q (High.field 0 d)

def EarlierActions (q T G : Obj β) : Prop :=
  ∀ i, Mem i T → ∃ r, Mem r G ∧ ¬ Mem (fst r) i ∧ ∃ d, Mem d (snd r) ∧ ¬ Mem q (High.field 0 d)

theorem later_native (hp : Checked p) : Native2 Mem (LaterAction p) := by
  have q := @Term.coord (Obj β) 2 0
  have T := @Term.coord (Obj β) 2 1
  have t := Term.last (v := coords (α := Obj β) 2)
  have F := Term.last (v := Bind (coords (α := Obj β) 2))
  have a := (action_native hp).apply t.lift F
  have m := Bounded.mem (R := Mem) t.lift T.lift.lift
  have k := F.simple.bex (q.lift.lift.lift.simple.mem (simple_field 0 Term.last.simple)).neg
  exact (a.conj (.matrix (m.neg.conj k))).ex.ex

omit [Balanced β] in
theorem earlier_bounded {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {q T G : Γ → Obj β}
    (a : Simple v q) (b : Simple v T) (g : Simple v G) :
    Bounded Mem v (fun w => EarlierActions (q w) (T w) (G w)) := by
  have i := (Term.last (v := v)).simple
  have r := (Term.last (v := Bind v)).simple
  have m := (simple_fst r).mem i.lift
  have k := (simple_snd r).bex (a.lift.lift.lift.mem (simple_field 0 Term.last.simple)).neg
  exact b.ball (g.lift.bex (m.neg.conj k))

theorem quiet_iff (hp : Checked p) (b N : CofinalityIndex β) :
    Quiet hp b N ↔ ¬ LaterAction p (number b) (number N) := by
  constructor
  · rintro h ⟨t, F, a, ne, d, g, le⟩
    obtain ⟨n, rfl, rfl⟩ := (action_iff hp).1 a
    have f : Fires hp n d := g
    exact ((key_le f).1 le).not_gt (h n (le_of_not_gt (mt number_mem.2 ne)) d f)
  · intro h n hn r f
    apply lt_of_not_ge
    intro le
    exact h ⟨_, _, (action_iff hp).2 ⟨n, rfl, rfl⟩, mt number_mem.1 hn.not_gt,
      r, f, (key_le f).2 le⟩

theorem earlier_iff (hp : Checked p) (b N : CofinalityIndex β) {G : Obj β}
    (g : ExactGraph (Action p) (number N) G) :
    EarlierActions (number b) (number N) G ↔
      ∀ i < N, ∃ t < N, i ≤ t ∧ ∃ d, Fires hp t d ∧ place d ≤ b := by
  constructor
  · intro a i hi
    obtain ⟨r, m, l, d, f, k⟩ := a _ (number_mem.2 hi)
    obtain ⟨j, h, F, u, rfl⟩ := (g r).1 m
    obtain ⟨t, rfl, rfl⟩ := (action_iff hp).1 u
    rw [fst_pair] at l
    rw [snd_pair] at f
    exact ⟨t, number_mem.1 h, le_of_not_gt (mt number_mem.2 l), d, f,
      (key_le (hp := hp) (n := t) f).1 k⟩
  · intro a i hi
    obtain ⟨j, hj, rfl⟩ := mem_number hi
    obtain ⟨t, h, l, d, f, k⟩ := a j hj
    have m : Mem (Eval.pair (number t) (winners hp t)) G :=
      (g _).2 ⟨_, number_mem.2 h, _, (action_iff hp).2 ⟨t, rfl, rfl⟩, rfl⟩
    refine ⟨_, m, ?_, d, ?_, (key_le f).2 k⟩
    · rw [fst_pair, number_mem]
      exact l.not_gt
    · rw [snd_pair]
      exact f

def FirstBound (p : Predicate β) (q T : Obj β) : Prop :=
  (¬ LaterAction p q T) ∧
    ∃ G, Restricted (sigmaOneCof β) (Action p) T G ∧ EarlierActions q T G

theorem bound_strict (hp : Checked p) : StrictGraph Mem (FirstBound p) := by
  let _ : Nonempty (Obj β) := ⟨zero⟩
  have q := @Term.coord (Obj β) 2 0
  have T := @Term.coord (Obj β) 2 1
  have a := (restriction_native limit (sigmaOneCof_le limit) (action_native hp)
    (action_total hp)).apply T.lift .last
  have m := earlier_bounded q.lift.simple T.lift.simple Term.last.simple
  exact (SigmaTwo.rejection (later_native hp)).conj (a.conj (.matrix m)).ex.strict

theorem bound_iff (hp : Checked p) (b N : CofinalityIndex β) :
    FirstBound p (number b) (number N) ↔ Least hp b N := by
  constructor
  · rintro ⟨q, G, g, e⟩
    refine ⟨(quiet_iff hp b N).2 q, fun i hi t => ?_⟩
    obtain ⟨n, _, a, d, f, k⟩ := (earlier_iff hp b N g.2).1 e i hi
    exact k.not_gt (t n a d f)
  · rintro ⟨q, m⟩
    have ad : Allowed (sigmaOneCof β) (number N) := by
      refine ⟨number_cut _, fun i hi => ?_⟩
      obtain ⟨j, _, rfl⟩ := mem_number hi
      exact number_cut _
    obtain ⟨G, g, _⟩ := restriction_total limit (action_native hp) (action_total hp) ad
    refine ⟨(quiet_iff hp b N).1 q, G, g, (earlier_iff hp b N g.2).2 ?_⟩
    intro i hi
    by_contra bad
    apply m i hi
    intro n le d f
    rcases lt_or_ge n N with lt | ge
    · exact lt_of_not_ge fun k => bad ⟨n, lt, le, d, f, k⟩
    · exact q n ge d f

end OrdinalRecursion.HighOrdinal

end
