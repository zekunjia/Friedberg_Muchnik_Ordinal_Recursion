module

public import Friedberg_Muchnik_Ordinal_Recursion.OrdinalSubset.Run
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.PartialBounds

namespace OrdinalRecursion.OrdinalSubset

@[expose] public section

open Order Ordinal HighOrdinal
open High (field snd snd_pair fst fst_pair simple_fst simple_snd simple_field simple_matrix)
open Eval (pair)

universe u

open Balanced renaming isLimit → limit

variable {β : Ordinal.{u}} [Balanced β] {p : Predicate β} {hp : Checked p}
  {d r q H L Y k a x z : Obj β} {i : Bool} {n m t : CofinalityIndex β}

def Last (H k x z : Obj β) : Prop :=
  ∃ u, Mem u H ∧ ∃ r, Mem r (snd u) ∧ High.field 0 r = k ∧ Mem x (High.field 5 r) ∧ block r = z ∧
    ∀ v, Mem v H → ∀ d, Mem d (snd v) → High.field 0 d = k →
      Mem x (High.field 5 d) → ¬Mem (fst u) (fst v)

omit [Balanced β] in
theorem last_native (H k : Obj β) : Native2 Mem (Last H k) := by
  let v := coords (α := Obj β) 2
  have y := @Term.coord (Obj β) 2
  have h := (Term.param (v := v) H).simple
  have a := (Term.param (v := v) k).simple
  have u := (Term.last (v := v)).simple
  have r := (Term.last (v := Bind v)).simple
  have t := (Term.last (v := Bind (Bind v))).simple
  have q := (Term.last (v := Bind (Bind (Bind v)))).simple
  have w := ((simple_field 0 q).eq a.lift.lift.lift.lift).implies
    (((y 0).lift.lift.lift.lift.simple.mem (simple_field 5 q)).implies
      ((simple_fst u.lift.lift.lift).mem (simple_fst t.lift)).neg)
  have b := h.lift.lift.ball ((simple_snd t).ball w)
  exact .matrix (h.bex ((simple_snd u).bex (((simple_field 0 r).eq a.lift.lift).conj
    (((y 0).lift.lift.simple.mem (simple_field 5 r)).conj
      (((simple_field 10 r).eq (y 1).lift.lift.simple).conj b)))))

namespace Construction

variable {s : Construction β}

theorem last_iff : Last (s.history n) k x z ↔
    ∃ m < n, ∃ r, s.Acts m r ∧ High.field 0 r = k ∧ Mem x (High.field 5 r) ∧ block r = z ∧
      ∀ t < n, ∀ d, s.Acts t d → High.field 0 d = k → Mem x (High.field 5 d) → ¬m < t := by
  constructor
  · rintro ⟨u, hu, r, g, h, v, e, l⟩
    obtain ⟨m, mn, rfl⟩ := s.past.mp hu
    rw [snd_pair] at g
    refine ⟨m, mn, r, g, h, v, e, ?_⟩
    intro t tn d a f z mt
    apply l _ (s.past.mpr ⟨t, tn, rfl⟩) d (by rw [snd_pair]; exact a) f z
    rwa [fst_pair, fst_pair, number_mem]
  · rintro ⟨m, mn, r, g, h, v, e, l⟩
    refine ⟨_, s.past.mpr ⟨m, mn, rfl⟩, r, by rw [snd_pair]; exact g, h, v, e, ?_⟩
    intro u hu d a f z mt
    obtain ⟨t, tn, rfl⟩ := s.past.mp hu
    rw [snd_pair] at a
    rw [fst_pair, fst_pair, number_mem] at mt
    exact l _ tn _ a f z mt

theorem last_unique (a : Last (s.history n) k x Y) (b : Last (s.history n) k x z) : Y = z := by
  obtain ⟨m, mn, r, g, h, v, rfl, l⟩ := last_iff.mp a
  obtain ⟨t, tn, d, p, q, u, rfl, w⟩ := last_iff.mp b
  obtain rfl := le_antisymm (le_of_not_gt (w _ mn _ g h v)) (le_of_not_gt (l _ tn _ p q u))
  exact congrArg block (g.unique p)

theorem Acts.injury (a : s.Acts m r) (b : s.Acts n d) (mn : m < n)
    (eq : High.field 0 r = High.field 0 d) :
    ∃ t, m < t ∧ t < n ∧ ∃ q, s.Acts t q ∧ Higher q r ∧
      side q = (!side r) ∧ Mem (High.field 3 q) (High.field 5 r) := by
  have u := (b.respects a mn).2.2 eq
  unfold Clear at u
  push Not at u
  obtain ⟨x, hx, g⟩ := u
  obtain ⟨t, tn, q, f, i, rfl⟩ := s.entered_iff.mp g
  have diff : High.field 0 q ≠ High.field 0 r := fun e =>
    (Bool.not_eq_self _).mp (i.symm.trans (f.ok.1.same a.ok.1 e).1)
  have mt : m < t := by
    rcases lt_trichotomy m t with lt | rfl | lt
    · exact lt
    · exact (diff (congrArg (High.field 0) (f.unique a))).elim
    · exact (a.fresh.2.1 _ hx (i ▸ f.entered lt)).elim
  refine ⟨t, mt, tn, q, f, ?_, i, hx⟩
  exact (compare f.ok.1.small a.ok.1.small).resolve_right
    (fun z => z.elim diff fun e => (f.respects a mt).2.1 e hx)

theorem Acts.charge (a : s.Acts m r) (mn : m < n)
    (later : ∃ t < n, m < t ∧ ∃ d, s.Acts t d ∧ High.field 0 d = High.field 0 r) :
    ∃ t < n, ∃ q, s.Acts t q ∧ Higher q r ∧
      Last (s.history n) (High.field 0 r) (High.field 3 q) (block r) := by
  let W := {t | t < n ∧ m < t ∧ ∃ d, s.Acts t d ∧ High.field 0 d = High.field 0 r}
  obtain ⟨t, ⟨tn, mt, d, v, g⟩, w⟩ := wellFounded_lt.has_min W later
  obtain ⟨u, _, ut, q, f, p, i, hx⟩ := a.injury v mt g.symm
  refine ⟨u, ut.trans tn, q, f, p, last_iff.mpr ⟨m, mn, r, a, rfl, hx, rfl, ?_⟩⟩
  intro j jn b c l y mj
  have le := le_of_not_gt (w j ⟨jn, mj, b, c, l⟩)
  have sideq := i.trans (congrArg (!·) (a.ok.1.same c.ok.1 l.symm).1)
  exact c.fresh.2.1 _ y (sideq ▸ f.entered (ut.trans_le le))

def BoundedBefore (s : Construction β) (n : CofinalityIndex β) (δ b : Ordinal.{u}) : Prop :=
  ∀ m < n, ∀ r, s.Acts m r → Cut δ (High.field 0 r) → Cut b (block r)

theorem Acts.upper (a : s.Acts m r) : Cut (projectum β) (block r) := a.ok.2.1.1

theorem Acts.add_below (a : s.Acts m r) {b : Ordinal.{u}} (v : Cut b (block r)) :
    Cut b (High.field 3 r) :=
  (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans a.ok.2.1.2.1 v

theorem successor_bound (s : Construction β) (n : CofinalityIndex β) {δ b : Ordinal.{u}}
    (hδ : δ < projectum β) (hb : b < projectum β) (v : s.BoundedBefore n δ b) :
    ∃ j < projectum β, s.BoundedBefore n (succ δ) j := by
  let k := point limit (hδ.trans s.projectum_lt)
  obtain ⟨e, he, w⟩ := regular_partial_bound limit s.hd hb (last_native (s.history n) k)
    (fun _ _ _ _ _ _ => last_unique)
  have fin : ∃ a < projectum β, ∀ m < n, ∀ r, s.Acts m r → High.field 0 r = k →
      (¬∃ t < n, m < t ∧ ∃ d, s.Acts t d ∧ High.field 0 d = k) → Cut a (block r) := by
    by_cases z : ∃ m < n, ∃ r, s.Acts m r ∧ High.field 0 r = k ∧
        ¬∃ t < n, m < t ∧ ∃ d, s.Acts t d ∧ High.field 0 d = k
    · obtain ⟨t, tn, d, f, g, l⟩ := z
      obtain ⟨a, ha, bv⟩ := mem_toZFSet_iff.mp f.upper
      refine ⟨succ a, (projectum_limit limit).succ_lt ha, ?_⟩
      intro m mn r p eq last
      have mt := le_antisymm (le_of_not_gt fun q => l ⟨m, mn, q, r, p, eq⟩)
        (le_of_not_gt fun q => last ⟨t, tn, q, d, f, g⟩)
      subst m
      obtain rfl := p.unique f
      exact mem_toZFSet_iff.mpr ⟨a, lt_succ _, bv⟩
    · exact ⟨0, (projectum_limit limit).pos, fun m mn r p eq last =>
        (z ⟨m, mn, r, p, eq, last⟩).elim⟩
  obtain ⟨j, hj, f⟩ := fin
  refine ⟨max b (max j e), max_lt hb (max_lt hj he), ?_⟩
  intro m mn r p ck
  have g : Cut δ (High.field 0 r) ∨ High.field 0 r = k := by
    obtain ⟨i, hi, u⟩ := mem_toZFSet_iff.mp ck
    rcases (lt_succ_iff.mp hi).lt_or_eq with lt | rfl
    · exact .inl (mem_toZFSet_iff.mpr ⟨i, lt, u⟩)
    · exact .inr (Subtype.ext u.symm)
  rcases g with l | eq
  · exact toZFSet_subset_toZFSet_iff.mpr (le_max_left _ _) (v m mn r p l)
  refine toZFSet_subset_toZFSet_iff.mpr (le_max_right _ _) ?_
  by_cases last : ∃ t < n, m < t ∧ ∃ d, s.Acts t d ∧ High.field 0 d = k
  · rw [← eq] at last
    obtain ⟨t, tn, q, g, lt, l⟩ := p.charge mn last
    rw [eq] at l
    change Mem (High.field 0 q) (High.field 0 r) at lt
    rw [eq] at lt
    exact toZFSet_subset_toZFSet_iff.mpr (le_max_right _ _)
      (w _ _ (g.add_below (v _ tn _ g lt)) p.upper l)
  · exact toZFSet_subset_toZFSet_iff.mpr (le_max_left _ _) (f _ mn _ p eq last)

end Construction
end
end OrdinalRecursion.OrdinalSubset
