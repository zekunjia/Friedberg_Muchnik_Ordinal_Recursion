module

public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.ApproximateBounds

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Events
open Schedule Schedule.Histories Approximation

variable (h : IsSuccLimit β)
  {f : StrictCofinalityIndex β → StrictCofinalityIndex β → Prop}
  {r : Obj β → Obj β → Prop} {p : ObjRel3 β}

structure Record (h : IsSuccLimit β) (f : StrictCofinalityIndex β → StrictCofinalityIndex β → Prop)
    (r : Obj β → Obj β → Prop) (p : ObjRel3 β) : Prop where
  strict : StrictGraph Mem r
  total : ∀ n, ∃ H, r (obj h n) H
  test : Matrix3 p
  read : ∀ n H, r (obj h n) H → ∀ j t, t < n → (p H (obj h j) (obj h t) ↔ f j t)

def Bounds (p : ObjRel3 β) (G j n y : Obj β) : Prop :=
  ∀ t, Mem t n → p G j t → Mem t y

def Least (p : ObjRel3 β) (G j n y : Obj β) : Prop :=
  Bounds p G j n y ∧ ∀ x, Mem x y → ¬ Bounds p G j n x

variable (U : Record h f r p) {j n b : StrictCofinalityIndex β} {G : Obj β}

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {g i s y : Γ → Obj β}

theorem bounded (a : Matrix3 p) (hg : Term v g) (hi : Term v i) (hs : Term v s) (hy : Term v y) :
    Bounded Mem v (fun w => Bounds p (g w) (i w) (s w) (y w)) :=
  .ball hs ((a.apply hg.lift hi.lift .last).implies (.mem .last hy.lift))

theorem least_bounded (a : Matrix3 p) (hg : Term v g) (hi : Term v i) (hs : Term v s)
    (hy : Term v y) : Bounded Mem v (fun w => Least p (g w) (i w) (s w) (y w)) :=
  (bounded a hg hi hs hy).conj (.ball hy (bounded a hg.lift hi.lift hs.lift .last).neg)
end

abbrev expand (f : StrictCofinalityIndex β → StrictCofinalityIndex β → Prop)
    (i _ t : StrictCofinalityIndex β) := f i t

include U in
theorem bound_iff (u : r (obj h n) G) :
    Bounds p G (obj h j) (obj h n) (obj h b) ↔ Ahead (expand f) j.val n.val b.val := by
  unfold Bounds
  rw [all_prior h]
  constructor
  · intro e i eq t ht _ a
    obtain rfl : i = j := Subtype.ext eq
    exact (obj_mem h _ _).1 (e _ ht ((U.read n G u _ _ ht).2 a))
  · intro e t ht a
    exact (obj_mem h _ _).2 (e _ rfl _ ht j ((U.read n G u _ _ ht).1 a))

include U in
theorem least_iff (u : r (obj h n) G) :
    Least p G (obj h j) (obj h n) (obj h b) ↔ top (expand f) j.val n.val = b.val := by
  simp only [Least, all_prior h, bound_iff h U u]
  constructor
  · rintro ⟨a, z⟩
    exact (top_le a).eq_of_not_lt fun lt =>
      z ⟨_, top_small (expand f) _ _ n.property⟩ lt (upper _ _ _)
  · intro eq
    exact ⟨eq ▸ upper _ _ _, fun x hx q => (show x.val < b.val from hx).not_ge
      (eq.symm.le.trans (top_le q))⟩

include U in
theorem cumulative (k : StrictCofinalityIndex β) :
    Strict3 (@Mem β) (Cell k.val (top (expand f))) := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := @Term.coord (Obj β) 3
  have c := (Bounded.mem (R := Mem) (t 0) (.param (obj h k))).conj
    ((Bounded.cut h (cap h) (t 1)).conj (Bounded.cut h (cap h) (t 2)))
  have test := least_bounded U.test .last (t 0).lift (t 1).lift (t 2).lift
  have read := (U.strict.apply (t 1).lift .last).conj (SigmaOne.strict (.matrix test))
  refine ((SigmaOne.strict (.matrix c)).conj read.ex).congr ?_
  intro w
  change ((Mem (w 0) (obj h k) ∧ Cut (kappa β) (w 1) ∧ Cut (kappa β) (w 2)) ∧
    ∃ G, r (w 1) G ∧ Least p G (w 0) (w 1) (w 2)) ↔
      Cell k.val (top (expand f)) (w 0) (w 1) (w 2)
  generalize w 0 = x
  generalize w 1 = y
  generalize w 2 = z
  constructor
  · rintro ⟨⟨cx, cy, cz⟩, G, u, a⟩
    obtain ⟨i, ik, rfl⟩ := (within h).1 cx
    obtain ⟨n, rfl⟩ := of_cut h cy
    obtain ⟨b, rfl⟩ := of_cut h cz
    exact ⟨i.val, ik, n.val, n.property, rfl, rfl, congrArg toZFSet ((least_iff h U u).1 a)⟩
  · rintro ⟨i, hi, n, hn, e, t, d⟩
    let j : StrictCofinalityIndex β := ⟨i, hi.trans k.property⟩
    let s : StrictCofinalityIndex β := ⟨n, hn⟩
    let b : StrictCofinalityIndex β := ⟨_, top_small (expand f) i n hn⟩
    obtain rfl : x = obj h j := Subtype.ext e.symm
    obtain rfl : y = obj h s := Subtype.ext t.symm
    obtain rfl : z = obj h b := Subtype.ext d.symm
    obtain ⟨G, u⟩ := U.total s
    exact ⟨⟨(obj_mem h _ _).2 hi, obj_cut h s, obj_cut h b⟩, G, u,
      (least_iff h U (j := j) (b := b) u).2 rfl⟩

include U in
theorem earlier (k : StrictCofinalityIndex β) (hk : k.val < tau β)
    (v : ∀ j < k, ∃ n, ∀ t ≥ n, ¬ f j t) :
    ∃ cut, ∀ j < k, ∀ t ≥ cut, ¬ f j t := by
  let g := fun i => top (expand f) i (kappa β)
  have a : Approx β k.val (top (expand f)) g := by
    refine ⟨k.property.le, fun i _ n hn => top_small _ i n hn, cumulative h U k, ?_⟩
    intro i hi
    let j : StrictCofinalityIndex β := ⟨i, hi.trans k.property⟩
    obtain ⟨n, q⟩ := v j hi
    refine ⟨n.val, n.property, fun t ht le => le_antisymm (top_le ?_) (top_le ?_)⟩
    · exact fun r e u _ b a => upper (expand f) _ _ r e _ u.property b a
    · intro r e u _ b a
      obtain rfl : r = j := Subtype.ext e
      have small := lt_of_not_ge fun ge => q u ge a
      exact upper _ _ _ _ rfl _ (lt_of_lt_of_le (show u.val < n.val from small) le) b a
  obtain ⟨b, hb, d⟩ := a.bounded hk
  refine ⟨⟨b, hb⟩, fun j jk t ge m => ?_⟩
  exact (show b ≤ t.val from ge).not_gt ((upper (expand f) j.val (kappa β) _ rfl _ t.property j m).trans
    (d _ jk))

include U in
theorem settles (limit : tau β = kappa β)
    (injury : ∀ k s t, s < t → f k s → f k t → ∃ j < k, ∃ u, s ≤ u ∧ u < t ∧ f j u)
    (k : StrictCofinalityIndex β) :
    ∃ n, ∀ j ≤ k, ∀ s ≥ n, ¬ f j s := by
  have wf : WellFounded ((· < ·) : StrictCofinalityIndex β → _ → Prop) := wellFounded_lt
  induction k using wf.induction with
  | h k ih =>
    obtain ⟨n, e⟩ := earlier h U k (limit.symm ▸ k.property) (fun j l => by
      obtain ⟨t, a⟩ := ih j l
      exact ⟨t, a j le_rfl⟩)
    by_cases later : ∃ s ≥ n, f k s
    · obtain ⟨s, hs, a⟩ := later
      refine ⟨next h s, fun j hj t ht b => ?_⟩
      rcases hj.lt_or_eq with l | rfl
      · exact e j l t (hs.trans ((next_gt h s).le.trans ht)) b
      obtain ⟨i, hi, u, su, _, v⟩ := injury j s t ((next_le h _ _).mp ht) a b
      exact e i hi u (hs.trans su) v
    refine ⟨n, fun j hj t ht b => ?_⟩
    rcases hj.lt_or_eq with l | rfl
    · exact e j l t ht b
    · exact later ⟨t, ht, b⟩

end Events
end OrdinalRecursion.Splitting
