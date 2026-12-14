module

public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.FinishHistory
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.FinishSize

@[expose] public section

namespace OrdinalRecursion.Schedule.Histories
open Order Ordinal ZFSet Priority Finish

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)
  {f : StrictCofinalityIndex β → StrictCofinalityIndex β → StrictCofinalityIndex β → Prop}
  (U : Histories h f) {k n : StrictCofinalityIndex β} {G X : Obj β}

theorem has_iff (w : U.valid (obj h n) G) (j t : StrictCofinalityIndex β) (ht : t < n) :
    U.HasFinish h l G (obj h j) (obj h t) ↔ ∃ a, f j a t := by
  simp only [HasFinish, ex_dom h l, U.read n G w _ _ t ht]

include l in
theorem event_table (w : U.valid (obj h n) G) :
    ∃ F, ∀ j t, Event h F j t ↔ t < n ∧ ∃ a, f j a t := by
  let R := fun x y => Mem x (obj h n) ∧ Mem y (domain h l) ∧ U.HasFinish h l G y x
  have t := @Term.coord (Obj β) 2
  have test : Bounded Mem (coords 2) (fun u => R (u 0) (u 1)) :=
    .conj (.mem (t 0) (.param (obj h n))) (.conj (.mem (t 1) (.param (domain h l)))
      (U.has_test h l (.param G) (t 1) (t 0)))
  obtain ⟨F, _, r⟩ := internal_relation (X := obj h n) (Y := domain h l) (E := R)
    test (fun _ _ a => ⟨a.1, a.2.1⟩)
  refine ⟨F, fun j t => ?_⟩
  rw [Event, r]
  unfold R
  rw [obj_mem, and_iff_right (in_dom h l j)]
  exact and_congr_right fun ht => U.has_iff h l w j t ht

theorem isPrefix (w : U.valid (obj h n) G)
    (c : U.Correct h l (obj h k) (obj h n) G X) : Prefix h (Higher f k) n X := by
  intro x
  constructor
  · intro hx
    obtain ⟨zn, i, ik, a⟩ := c.1 x hx
    obtain ⟨t, tn, rfl⟩ := (within h).1 zn
    obtain ⟨j, jk, rfl⟩ := (within h).1 ik
    obtain ⟨b, hit⟩ := (U.has_iff h l w _ _ tn).1 a
    exact ⟨t, tn, ⟨j, b, jk, hit⟩, rfl⟩
  · rintro ⟨t, tn, ⟨j, b, jk, hit⟩, rfl⟩
    have m := (obj_mem h _ _).2 tn
    exact c.2 _ m ⟨m, _, (obj_mem h _ _).2 jk, (U.has_iff h l w _ _ tn).2 ⟨b, hit⟩⟩

include U l in
theorem earlier_bound
    (single : ∀ i j a b t, f i a t → f j b t → i = j)
    (gap : ∀ j, j < k → ∀ a b s t, s < t → f j a s → f j b t →
      ∃ v, s < v ∧ v < t ∧ Higher f j v)
    (hk : k.val < theta β) (large : ω < theta β) (s : theta β < kappa β) :
    ∃ cut, ∀ t, cut ≤ t → ¬ Higher f k t := by
  refine bound_by_ranks h l (U.good_strict h l k) ?_ ?_ s
  · rintro X ⟨x, hx, G, w, c⟩
    obtain ⟨n, rfl⟩ := (in_domain h l).1 hx
    have p := U.isPrefix h l w c
    obtain ⟨F, r⟩ := U.event_table h l w
    have u : Support h F k X := by
      intro x
      rw [p]
      constructor
      · rintro ⟨t, tn, ⟨j, a, jk, hit⟩, rfl⟩
        exact ⟨t, rfl, j, jk, (r _ _).2 ⟨tn, a, hit⟩⟩
      · rintro ⟨t, rfl, j, jk, ev⟩
        obtain ⟨tn, a, hit⟩ := (r _ _).1 ev
        exact ⟨t, tn, ⟨j, a, jk, hit⟩, rfl⟩
    refine ⟨⟨_, p⟩, small h l ?_ u hk large s.le⟩
    constructor
    · intro j i t ej ei
      obtain ⟨_, a, fa⟩ := (r _ _).1 ej
      obtain ⟨_, b, fb⟩ := (r _ _).1 ei
      exact single _ _ _ _ _ fa fb
    · intro j jk x y lt ex ey
      obtain ⟨_, a, fa⟩ := (r _ _).1 ex
      obtain ⟨yn, b, fb⟩ := (r _ _).1 ey
      obtain ⟨v, xv, vy, i, c, ij, fc⟩ := gap _ jk a b _ _ lt fa fb
      exact ⟨v, vy, xv, i, ij, (r _ _).2 ⟨vy.trans yn, c, fc⟩⟩
  · intro t ht
    obtain ⟨X, u, q⟩ := U.good_exists h l k (next h t)
    exact ⟨X, u, (q.at_time h t).2 ⟨next_gt h t, ht⟩⟩

include h in
theorem finite_earlier (hk : k.val < ω)
    (b : ∀ v, v < k → ∃ n, ∀ a t, n ≤ t → ¬ f v a t) :
    ∃ cut, ∀ t, cut ≤ t → ¬ Higher f k t := by
  let _ : Finite (Set.Iio k.val) := finite_Iio_of_lt_omega0 hk
  let _ : Nonempty (StrictCofinalityIndex β) := ⟨start h⟩
  let v : Set.Iio k.val → StrictCofinalityIndex β :=
    fun i => ⟨i.val, lt_trans (show i.val < k.val from i.property) k.property⟩
  have a (i) := b (v i) i.property
  choose n late using a
  obtain ⟨y, hy⟩ := (Set.finite_range n).bddAbove
  refine ⟨y, ?_⟩
  rintro t yt ⟨j, c, jk, hit⟩
  let i : Set.Iio k.val := ⟨j.val, jk⟩
  exact late i c t ((hy (Set.mem_range_self i)).trans yt) hit

end OrdinalRecursion.Schedule.Histories
