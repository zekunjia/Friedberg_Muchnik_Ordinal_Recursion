module

public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.ApproximateBounds

@[expose] public section

namespace OrdinalRecursion.Schedule.Histories

open Order Ordinal ZFSet Priority

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)
  {f : StrictCofinalityIndex β → StrictCofinalityIndex β → StrictCofinalityIndex β → Prop}
  (U : Histories h f)

def Window (j n u : StrictCofinalityIndex β) (x y : Obj β) : Prop :=
  (Mem x (obj h (next h u)) ∧ Mem y (domain h l) ∧ ¬Mem y (obj h n)) ∧
    ∃ d, Mem d (domain h l) ∧ Mem y d ∧ ∃ G, U.valid d G ∧ U.hit G (obj h j) x y

theorem window_strict (j n u : StrictCofinalityIndex β) : StrictGraph Mem (U.Window h l j n u) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have x := @Term.coord (Obj β) 2 0
  have y := @Term.coord (Obj β) 2 1
  have d := Term.last (v := coords (α := Obj β) 2)
  have cap := (Bounded.mem (R := Mem) x (.param (obj h (next h u)))).conj
    ((Bounded.mem y (.param (domain h l))).conj (Bounded.mem y (.param (obj h n))).neg)
  have t := U.test.apply .last (.param (obj h j)) x.lift.lift y.lift.lift
  have r := ((U.strict.apply d.lift .last).conj (SigmaOne.strict (.matrix t))).ex
  exact (SigmaOne.strict (.matrix cap)).conj
    ((SigmaOne.strict (.matrix (.mem d (.param (domain h l))))).conj
      ((SigmaOne.strict (.matrix (.mem y.lift d))).conj r)).ex

theorem window_iff (j n u a t : StrictCofinalityIndex β) :
    U.Window h l j n u (obj h a) (obj h t) ↔ a ≤ u ∧ n ≤ t ∧ f j a t := by
  have q : a < next h u ↔ a ≤ u :=
    (show a.val < succ u.val ↔ a.val ≤ u.val from lt_succ_iff)
  simp only [Window, obj_mem, q, not_lt, ex_dom h l, in_dom h l, true_and]
  constructor
  · rintro ⟨⟨p, r⟩, d, td, G, v, w⟩
    exact ⟨p, r, (U.read _ _ v _ _ _ td).1 w⟩
  · rintro ⟨p, r, w⟩
    obtain ⟨G, v⟩ := U.existsAt (next h t)
    exact ⟨⟨p, r⟩, _, next_gt h t, G, v, (U.read _ _ v _ _ _ (next_gt h t)).2 w⟩

include U l in
theorem partial_bound (j n u : StrictCofinalityIndex β) (ht : (next h u).val < theta β)
    (single : ∀ a, a ≤ u → ∀ s t, n ≤ s → n ≤ t → f j a s → f j a t → s = t) :
    ∃ cut, ∀ a, a ≤ u → ∀ t, cut ≤ t → ¬ f j a t := by
  have one : ∀ x y z, U.Window h l j n u x y → U.Window h l j n u x z → y = z := by
    intro x y z p q
    obtain ⟨a, _, rfl⟩ := (within h).1 p.1.1
    obtain ⟨s, rfl⟩ := (in_domain h l).1 p.1.2.1
    obtain ⟨t, rfl⟩ := (in_domain h l).1 q.1.2.1
    obtain ⟨au, ns, fs⟩ := (U.window_iff h l _ _ _ _ _).1 p
    obtain ⟨_, nt, ft⟩ := (U.window_iff h l _ _ _ _ _).1 q
    exact (obj_eq h _ _).2 (single _ au _ _ ns nt fs ft)
  obtain ⟨b, r⟩ := bounded_partial h l (next h u).property ht
    (U.window_strict h l j n u) (fun _ _ p => p.1.1) (fun _ _ p => p.1.2.1) one
  refine ⟨max n b, fun a au t late e => ?_⟩
  have v := (U.window_iff h l j n u a t).2 ⟨au, (le_max_left _ _).trans late, e⟩
  exact ((le_max_right n b).trans late).not_gt ((obj_mem h _ _).1 (r _ _ v))

include U l in
theorem collection (D : Enrollment h) (k : StrictCofinalityIndex β) (hk : k.val < D.length)
    (atSlot : ∀ j a t, f j a t → ∃ n, next h n = t ∧ D.enabled (second j) a n)
    (single : ∀ i j a b t, f i a t → f j b t → i = j)
    (gap : ∀ j a s t, s < t → f j a s → f j a t →
      ∃ v, s < v ∧ v < t ∧ Higher f j v) :
    GroupCollection f k := by
  have left (j : StrictCofinalityIndex β) (hj : j < k) : j.val < D.length :=
    lt_trans (show j.val < k.val from hj) hk
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have small : (second j).val < D.length :=
      (Pairing.snd_le _).trans_lt (left j hj)
    obtain ⟨n, u, w⟩ := D.late _ small
    refine ⟨next h n, u, ?_⟩
    intro a t nt e
    obtain ⟨s, rfl, x⟩ := atSlot j a t e
    have ns : n ≤ s := le_of_not_gt fun lt => (next_gt h n).not_ge
      (nt.trans ((next_le h _ _).2 lt))
    exact w a s ns x
  · intro j _ n u one
    rcases D.regime with ⟨eq, _⟩ | ⟨_, _, unique⟩
    · exact U.partial_bound h l j n u (eq.symm ▸ (next h u).property) one
    have z (a t) (r : f j a t) : a = start h := by
      obtain ⟨_, _, v⟩ := atSlot j a t r
      exact unique _ _ _ v
    by_cases active : ∃ a t, a ≤ u ∧ n ≤ t ∧ f j a t
    · obtain ⟨a, t, au, nt, e⟩ := active
      refine ⟨max n (next h t), fun b _ s hs v => ?_⟩
      obtain rfl := (z a t e).trans (z b s v).symm
      have eq := one _ au _ _ nt ((le_max_left _ _).trans hs) e v
      exact (next_gt h t).not_ge (((le_max_right _ _).trans hs).trans_eq eq.symm)
    · exact ⟨n, fun a au t nt v => active ⟨a, t, au, nt, v⟩⟩
  · intro j hj w
    have sm := lt_of_le_of_lt (show j.val ≤ k.val from hj) hk
    rcases D.regime with ⟨_, eq⟩ | ⟨eq, lt, unique⟩
    · exact U.approximate_earlier h l j (sm.trans_eq eq) w
    have tj := sm.trans_eq eq
    rcases lt_or_ge j.val ω with fin | inf
    · exact finite_earlier h fin w
    apply U.earlier_bound h l single _ tj (inf.trans_lt tj) lt
    intro i _ a b s t st r q
    obtain ⟨_, _, v⟩ := atSlot i a s r
    obtain ⟨_, _, u⟩ := atSlot i b t q
    obtain rfl := (unique _ _ _ v).trans (unique _ _ _ u).symm
    exact gap i a s t st r q

end OrdinalRecursion.Schedule.Histories
