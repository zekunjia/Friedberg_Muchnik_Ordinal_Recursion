module

public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.EarlierBounds

@[expose] public section

namespace OrdinalRecursion.Schedule.Histories
open Order Ordinal ZFSet Priority Approximation

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)
  {f : StrictCofinalityIndex β → StrictCofinalityIndex β → StrictCofinalityIndex β → Prop}
  (U : Histories h f) {j n b : StrictCofinalityIndex β} {G : Obj β}

def Ahead
    (f : StrictCofinalityIndex β → StrictCofinalityIndex β → StrictCofinalityIndex β → Prop)
    (i s y : Ordinal.{u}) : Prop :=
  ∀ j : StrictCofinalityIndex β, j.val = i → ∀ t : StrictCofinalityIndex β, t.val < s →
    ∀ a, f j a t → t.val < y

noncomputable def top
    (f : StrictCofinalityIndex β → StrictCofinalityIndex β → StrictCofinalityIndex β → Prop)
    (i s : Ordinal.{u}) :=
  sInf {y | Ahead f i s y}

theorem top_le {i s y : Ordinal.{u}} (v : Ahead f i s y) : top f i s ≤ y :=
  csInf_le (s := {y | Ahead f i s y}) ⟨0, fun _ _ => zero_le⟩ v

theorem upper
    (f : StrictCofinalityIndex β → StrictCofinalityIndex β → StrictCofinalityIndex β → Prop)
    (i s : Ordinal.{u}) :
    Ahead f i s (top f i s) :=
  csInf_mem (s := {y | Ahead f i s y}) ⟨s, fun _ _ _ a _ _ => a⟩

theorem top_small
    (f : StrictCofinalityIndex β → StrictCofinalityIndex β → StrictCofinalityIndex β → Prop)
    (i s : Ordinal.{u})
    (hs : s < kappa β) : top f i s < kappa β :=
  (top_le (f := f) (i := i) (s := s) (y := s) (fun _ _ _ ht _ _ => ht)).trans_lt hs

def Before (G j n y : Obj β) : Prop :=
  ∀ t, Mem t n → U.HasFinish h l G j t → Mem t y

def FirstBound (G j n y : Obj β) : Prop :=
  Before h l U G j n y ∧ ∀ x, Mem x y → ¬ Before h l U G j n x

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {g i s y : Γ → Obj β}

theorem before_bounded (hg : Term v g) (hi : Term v i) (hs : Term v s) (hy : Term v y) :
    Bounded Mem v (fun w => U.Before h l (g w) (i w) (s w) (y w)) :=
  .ball hs ((U.has_test h l hg.lift hi.lift .last).implies (.mem .last hy.lift))

theorem first_bounded (hg : Term v g) (hi : Term v i) (hs : Term v s) (hy : Term v y) :
    Bounded Mem v (fun w => U.FirstBound h l (g w) (i w) (s w) (y w)) :=
  (U.before_bounded h l hg hi hs hy).conj
    (.ball hy (U.before_bounded h l hg.lift hi.lift hs.lift .last).neg)
end

theorem before_iff (u : U.valid (obj h n) G) :
    U.Before h l G (obj h j) (obj h n) (obj h b) ↔ Ahead f j.val n.val b.val := by
  unfold Before
  rw [all_prior h]
  constructor
  · intro e i eq t ht a r
    obtain rfl : i = j := Subtype.ext eq
    exact (obj_mem h _ _).1 (e _ ht ((U.has_iff h l u _ _ ht).2 ⟨a, r⟩))
  · intro e t ht r
    obtain ⟨a, z⟩ := (U.has_iff h l u _ _ ht).1 r
    exact (obj_mem h _ _).2 (e _ rfl _ ht _ z)

theorem first_iff (u : U.valid (obj h n) G) :
    U.FirstBound h l G (obj h j) (obj h n) (obj h b) ↔ top f j.val n.val = b.val := by
  simp only [FirstBound, all_prior h, U.before_iff h l u]
  constructor
  · rintro ⟨a, z⟩
    exact (top_le a).eq_of_not_lt fun lt =>
      z ⟨_, top_small f _ _ n.property⟩ lt (upper f _ _)
  · intro eq
    exact ⟨eq ▸ upper f _ _, fun x hx q => (show x.val < b.val from hx).not_ge
      (eq.symm.le.trans (top_le q))⟩

include l U in
theorem top_strict (k : StrictCofinalityIndex β) : Strict3 (@Mem β) (Cell k.val (top f)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := @Term.coord (Obj β) 3
  have cap := (Bounded.mem (R := Mem) (t 0) (.param (obj h k))).conj
    ((Bounded.mem (t 1) (.param (domain h l))).conj (.mem (t 2) (.param (domain h l))))
  have test := U.first_bounded h l .last (t 0).lift (t 1).lift (t 2).lift
  have read := (U.strict.apply (t 1).lift .last).conj (SigmaOne.strict (.matrix test))
  refine ((SigmaOne.strict (.matrix cap)).conj read.ex).congr ?_
  intro w
  change ((Mem (w 0) (obj h k) ∧ Mem (w 1) (domain h l) ∧ Mem (w 2) (domain h l)) ∧
    ∃ G, U.valid (w 1) G ∧ U.FirstBound h l G (w 0) (w 1) (w 2)) ↔
      Cell k.val (top f) (w 0) (w 1) (w 2)
  generalize w 0 = x
  generalize w 1 = y
  generalize w 2 = z
  constructor
  · rintro ⟨⟨cx, cy, cz⟩, G, u, a⟩
    obtain ⟨i, ik, rfl⟩ := (within h).1 cx
    obtain ⟨n, rfl⟩ := (in_domain h l).1 cy
    obtain ⟨b, rfl⟩ := (in_domain h l).1 cz
    exact ⟨i.val, ik, n.val, n.property, rfl, rfl, congrArg toZFSet ((U.first_iff h l u).1 a)⟩
  · rintro ⟨i, hi, n, hn, e, r, d⟩
    let j : StrictCofinalityIndex β := ⟨i, hi.trans k.property⟩
    let s : StrictCofinalityIndex β := ⟨n, hn⟩
    let b : StrictCofinalityIndex β := ⟨_, top_small f i n hn⟩
    obtain rfl : x = obj h j := Subtype.ext e.symm
    obtain rfl : y = obj h s := Subtype.ext r.symm
    obtain rfl : z = obj h b := Subtype.ext d.symm
    obtain ⟨G, u⟩ := U.existsAt s
    exact ⟨⟨(obj_mem h _ _).2 hi, in_dom h l s, in_dom h l b⟩, G, u,
      (U.first_iff h l (j := j) (b := b) u).2 rfl⟩

include U l in
theorem approximate_earlier (k : StrictCofinalityIndex β) (hk : k.val < tau β)
    (v : ∀ j, j < k → ∃ n, ∀ a t, n ≤ t → ¬ f j a t) :
    ∃ cut, ∀ t, cut ≤ t → ¬ Higher f k t := by
  let g := fun i => top f i (kappa β)
  have a : Approx β k.val (top f) g := by
    refine ⟨k.property.le, fun i _ n hn => top_small f i n hn, U.top_strict h l k, ?_⟩
    intro i hi
    let j : StrictCofinalityIndex β := ⟨i, hi.trans k.property⟩
    obtain ⟨n, q⟩ := v j hi
    refine ⟨n.val, n.property, fun t ht le => le_antisymm (top_le ?_) (top_le ?_)⟩
    · exact fun r e u _ b f' => upper f _ _ r e _ u.property b f'
    · intro r e u _ b f'
      obtain rfl : r = j := Subtype.ext e
      have small := lt_of_not_ge fun ge => q b u ge f'
      exact upper f _ _ _ rfl _ (lt_of_lt_of_le (show u.val < n.val from small) le) b f'
  obtain ⟨b, hb, r⟩ := a.bounded hk
  refine ⟨⟨b, hb⟩, ?_⟩
  rintro t ge ⟨j, c, jk, p⟩
  exact (show b ≤ t.val from ge).not_gt ((upper f j.val (kappa β) _ rfl _ t.property _ p).trans
    (r _ jk))

end OrdinalRecursion.Schedule.Histories
