module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Order.WellFounded

namespace OrdinalRecursion.Allocation

@[expose] public section

universe u v w x

variable {α : Type u} {T : Type v} {Q : Type w} {P : Type x}

def Fits (X : α → Prop) (I : Type*) : Prop :=
  ∃ f : Subtype X → I, Function.Injective f

theorem fits_of_cover {I : Type*} {X : α → Prop} (f : I → Option α)
    (h : ∀ y, X y → ∃ i, f i = some y) : Fits X I := by
  let g (y : Subtype X) := (h y.val y.property).choose
  have hg (y : Subtype X) : f (g y) = some y.val := (h y.val y.property).choose_spec
  refine ⟨g, fun a b hab => Subtype.ext (Option.some.inj ?_)⟩
  exact (hg a).symm.trans ((congrArg f hab).trans (hg b))

noncomputable def pick (X : α → Prop) : Option α := by
  classical
  exact if h : ∃ y, X y then some h.choose else none

theorem pick_spec {X : α → Prop} {y : α} (h : pick X = some y) : X y := by
  unfold pick at h
  split at h
  · rename_i hX
    exact Option.some.inj h ▸ hX.choose_spec
  · contradiction

theorem pick_some {X : α → Prop} (h : ∃ y, X y) : ∃ y, pick X = some y := by
  exact ⟨h.choose, dite_eq_left h⟩

structure Selector (α : Type u) where
  choose : (α → Prop) → Option α
  spec : ∀ {X : α → Prop} {y : α}, choose X = some y → X y
  some_of_exists : ∀ {X : α → Prop}, (∃ y, X y) → ∃ y, choose X = some y

noncomputable def Selector.arbitrary : Selector α := ⟨pick, pick_spec, pick_some⟩

noncomputable def Selector.byRank {ρ : Type*} [LT ρ] [WellFoundedLT ρ]
    (key : α → ρ) : Selector α where
  choose X := pick fun y => X y ∧ ∀ z, X z → ¬ key z < key y
  spec h := (pick_spec h).1
  some_of_exists {X} h :=
    pick_some ((wellFounded_lt.onFun (f := key)).has_min {y | X y} h)

theorem Selector.byRank_min {ρ : Type*} [LT ρ] [WellFoundedLT ρ]
    {key : α → ρ} {X : α → Prop} {y : α} (h : (Selector.byRank key).choose X = some y)
    {z : α} (hz : X z) : ¬ key z < key y :=
  (pick_spec h).2 z hz

structure Plan (α : Type u) (T : Type v) (Q : Type w) (P : Type x) where
  below : α → Prop
  D : α → Prop
  one : α
  oneBelow : below one
  oneOutside : ¬ D one
  within : ∀ y, D y → below y
  layer : α → T
  request : P → Q
  side : Q → Bool
  exposure : Q → T
  W : Q → α → Prop
  sectionOf : Q → (α → Prop) → α → Prop
  announced : T → Q → α → T → Prop
  selector : Selector α := Selector.arbitrary

structure Stage (α : Type u) (P : Type x) where
  live : Bool → α → Prop
  assign : P → Option α

namespace Plan

variable (a : Plan α T Q P)

def hand (p : P) : Bool := a.side (a.request p)

def time (p : P) : T := a.exposure (a.request p)

def released (q : Q) (y : α) (v : T) : Prop := ∃ s, a.announced s q y v

variable [LinearOrder T] [LinearOrder P]

def cleared (t : T) (q : Q) (y : α) : Prop :=
  ∃ v, v < t ∧ ∃ s, s ≤ t ∧ a.announced s q y v

def nextLive (t : T) (past : ∀ s, s < t → Stage α P) (i : Bool) (y : α) : Prop :=
  a.D y ∧ (∀ s (hs : s < t), (past s hs).live i y) ∧
    (a.layer y < t → ∃ p, ∃ hp : a.time p < t, a.hand p = i ∧
      (past (a.time p) hp).assign p = some y ∧ ¬ a.cleared t (a.request p) y)

def candidates (q : Q) (L : α → Prop) (y : α) : Prop :=
  a.W q y ∧ L y ∧ a.sectionOf q L y

def allowed (t : T) (past : ∀ s, s < t → Stage α P) (p : P) (y : α) : Prop :=
  a.time p = t ∧ a.candidates (a.request p) (a.nextLive t past (a.hand p)) y ∧
    ∀ r (hr : a.time r < t), a.hand r = a.hand p → r ≤ p →
      (past (a.time r) hr).assign r ≠ some y

noncomputable def fill (t : T) (past : ∀ s, s < t → Stage α P)
    (p : P) (earlier : ∀ r, r < p → Option α) : Option α :=
  a.selector.choose fun y => a.allowed t past p y ∧
    ∀ r (hr : r < p), a.hand r = a.hand p → earlier r hr ≠ some y

variable [WellFoundedLT P]

noncomputable def advance (t : T) (past : ∀ s, s < t → Stage α P) : Stage α P :=
  ⟨a.nextLive t past, WellFoundedLT.fix (motive := fun _ => Option α) (a.fill t past)⟩

variable [WellFoundedLT T]

noncomputable def run : T → Stage α P :=
  WellFoundedLT.fix (motive := fun _ => Stage α P) a.advance

theorem run_eq (t : T) : a.run t = a.advance t (fun s _ => a.run s) :=
  WellFoundedLT.fix_eq (motive := fun _ => Stage α P) a.advance t

def live (t : T) (i : Bool) (y : α) : Prop := (a.run t).live i y

noncomputable def assignment (p : P) : Option α := (a.run (a.time p)).assign p

def assigned (q : Q) (y : α) : Prop :=
  ∃ p, a.request p = q ∧ a.assignment p = some y

def pool (q : Q) : α → Prop := a.candidates q (a.live (a.exposure q) (a.side q))

theorem live_iff (t : T) (i : Bool) (y : α) :
    a.live t i y ↔ a.D y ∧ (∀ s, s < t → a.live s i y) ∧
      (a.layer y < t → ∃ p, a.time p < t ∧ a.hand p = i ∧
        a.assignment p = some y ∧ ¬ a.cleared t (a.request p) y) := by
  change (a.run t).live i y ↔ _
  rw [a.run_eq t]
  simp only [advance, nextLive, exists_prop, assignment, live]

theorem assign_eq (t : T) (p : P) :
    (a.run t).assign p = a.selector.choose fun y =>
      (a.time p = t ∧ a.candidates (a.request p) (a.live t (a.hand p)) y ∧
        ∀ r, a.time r < t → a.hand r = a.hand p → r ≤ p → a.assignment r ≠ some y) ∧
      ∀ r, r < p → a.hand r = a.hand p → (a.run t).assign r ≠ some y := by
  unfold live
  rw [a.run_eq t]
  exact WellFoundedLT.fix_eq (motive := fun _ => Option α)
    (a.fill t fun s _ => a.run s) p

theorem assignment_spec {p : P} {y : α} (h : a.assignment p = some y) :
    a.pool (a.request p) y ∧
    (∀ r, a.time r < a.time p → a.hand r = a.hand p → r ≤ p → a.assignment r ≠ some y) ∧
    (∀ r, r < p → a.hand r = a.hand p → a.time r = a.time p → a.assignment r ≠ some y) := by
  rw [assignment, a.assign_eq] at h
  obtain ⟨⟨_, hy, hprev⟩, hsame⟩ := a.selector.spec h
  refine ⟨hy, hprev, fun r hr hi ht => ?_⟩
  rw [assignment, ht]
  exact hsame r hr hi

theorem assigned_mem {q : Q} {y : α} (h : a.assigned q y) : a.pool q y := by
  obtain ⟨p, rfl, hp⟩ := h
  exact (a.assignment_spec hp).1

theorem unique_at_exposure {p r : P} {y : α} (hi : a.hand r = a.hand p)
    (ht : a.time r = a.time p) (hp : a.assignment p = some y)
    (hr : a.assignment r = some y) : r = p := by
  rcases lt_trichotomy r p with h | h | h
  · exact ((a.assignment_spec hp).2.2 r h hi ht hr).elim
  · exact h
  · exact ((a.assignment_spec hr).2.2 p h hi.symm ht.symm hp).elim

theorem rank_decreases {p r : P} {y : α} (hi : a.hand r = a.hand p)
    (ht : a.time r < a.time p) (hp : a.assignment p = some y)
    (hr : a.assignment r = some y) : p < r :=
  lt_of_not_ge fun h => (a.assignment_spec hp).2.1 r ht hi h hr

theorem cover_of_unfilled {p : P} (hn : ¬ ∃ y, a.assignment p = some y)
    {y : α} (hy : a.pool (a.request p) y) :
    ∃ r : {r : P // r ≤ p}, a.assignment r.val = some y := by
  by_contra h
  apply hn
  unfold assignment
  rw [a.assign_eq]
  apply a.selector.some_of_exists
  refine ⟨y, ⟨rfl, hy, fun r _ _ hr he => h ⟨⟨r, hr⟩, he⟩⟩, ?_⟩
  intro r hr _ he
  have ht : a.time r = a.time p := by
    rw [a.assign_eq] at he
    exact (a.selector.spec he).1.1
  apply h
  refine ⟨⟨r, hr.le⟩, ?_⟩
  change (a.run (a.time r)).assign r = some y
  rwa [ht]

theorem matched (p : P)
    (h : ¬ Fits (a.pool (a.request p)) {r : P // r ≤ p}) :
    ∃ y, a.assignment p = some y := by
  by_contra hn
  exact h (fits_of_cover (fun r : {r : P // r ≤ p} => a.assignment r.val)
    (fun _ hy => a.cover_of_unfilled hn hy))

theorem assigned_fits (q : Q) : Fits (a.assigned q) {p : P // a.request p = q} := by
  apply fits_of_cover (fun p : {p : P // a.request p = q} => a.assignment p.val)
  rintro y ⟨p, hp, hy⟩
  exact ⟨⟨p, hp⟩, hy⟩

theorem finite_assignments (i : Bool) (y : α) :
    {p : P | a.hand p = i ∧ a.assignment p = some y}.Finite := by
  let S := {p : P // a.hand p = i ∧ a.assignment p = some y}
  have : WellFoundedGT S := by
    refine ((wellFounded_lt (α := T)).onFun (f := fun p : S => a.time p.val)).mono ?_
    intro p r h
    change r.val < p.val at h
    have hi := p.property.1.trans r.property.1.symm
    rcases lt_trichotomy (a.time p.val) (a.time r.val) with ht | ht | ht
    · exact ht
    · exact (h.ne (a.unique_at_exposure hi ht r.property.2 p.property.2).symm).elim
    · exact (h.not_ge (a.rank_decreases hi.symm ht p.property.2 r.property.2).le).elim
  exact Finite.of_wellFoundedLT_of_wellFoundedGT S

theorem live_antitone {s t : T} (hst : s ≤ t) {i : Bool} {y : α}
    (hy : a.live t i y) : a.live s i y := by
  rcases hst.eq_or_lt with rfl | h
  · exact hy
  · exact ((a.live_iff _ _ _).mp hy).2.1 s h

theorem live_of_layer {y : α} (hy : a.D y) (i : Bool) {t : T}
    (ht : t ≤ a.layer y) : a.live t i y := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    exact (a.live_iff _ _ _).mpr ⟨hy, fun s hs => ih s hs (hs.le.trans ht),
      fun h => (ht.not_gt h).elim⟩

theorem survives {p : P} {y : α} (hp : a.assignment p = some y)
    {u : T} (hn : ∀ v, v < u → ¬ a.released (a.request p) y v) :
    a.live u (a.hand p) y := by
  have hs : a.live (a.time p) (a.hand p) y := (a.assignment_spec hp).1.2.1
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    rcases lt_or_ge (a.time p) u with ht | ht
    · refine (a.live_iff _ _ _).mpr ⟨((a.live_iff _ _ _).mp hs).1, ?_, ?_⟩
      · exact fun s hsu => ih s hsu fun v hv => hn v (hv.trans hsu)
      · refine fun _ => ⟨p, ht, rfl, hp, ?_⟩
        rintro ⟨v, hv, s, _, h⟩
        exact hn v hv ⟨s, h⟩
    · exact a.live_antitone ht hs

theorem assigned_survives {q : Q} {y : α} (hy : a.assigned q y) {u : T}
    (hn : ∀ v, v < u → ¬ a.released q y v) : a.live u (a.side q) y := by
  obtain ⟨p, rfl, hp⟩ := hy
  exact a.survives hp hn

theorem common_stage [NoMaxOrder T] {i : Bool} {y : α}
    (h : ∀ p, a.hand p = i → a.assignment p = some y →
      ∃ v, a.released (a.request p) y v) :
    ∃ t, a.layer y < t ∧ ∀ p, a.hand p = i → a.assignment p = some y →
      a.cleared t (a.request p) y := by
  let S := {p : P // a.hand p = i ∧ a.assignment p = some y}
  have : Finite S := a.finite_assignments i y
  have : Nonempty T := ⟨a.layer y⟩
  have cutoff (p : S) : ∃ b, ∀ t, b < t → a.cleared t (a.request p.val) y := by
    obtain ⟨v, s, hs⟩ := h p.val p.property.1 p.property.2
    refine ⟨max v s, fun t ht => ⟨v, ?_, s, ?_, hs⟩⟩
    · exact lt_of_le_of_lt (le_max_left _ _) ht
    · exact (le_max_right _ _).trans ht.le
  let b (p : S) := (cutoff p).choose
  obtain ⟨k, hk⟩ := (Set.finite_range b).bddAbove
  obtain ⟨t, ht⟩ := exists_gt (max (a.layer y) k)
  refine ⟨t, lt_of_le_of_lt (le_max_left _ _) ht, fun p hi hp => ?_⟩
  let r : S := ⟨p, hi, hp⟩
  exact (cutoff r).choose_spec t
    (lt_of_le_of_lt ((hk (Set.mem_range_self r)).trans (le_max_right _ _)) ht)

def A (i : Bool) (y : α) : Prop :=
  (a.below y ∧ ¬ a.D y ∧ y ≠ a.one) ∨ (a.D y ∧ ∃ t, ¬ a.live t i y)

theorem A_below {i : Bool} {y : α} (h : a.A i y) : a.below y :=
  h.elim And.left (fun hD => a.within y hD.1)

theorem account [NoMaxOrder T] (i : Bool) (y : α) :
    (a.below y ∧ ¬ a.A i y) ↔ y = a.one ∨
      ∃ q, a.side q = i ∧ a.assigned q y ∧ ∀ v, ¬ a.released q y v := by
  constructor
  · rintro ⟨hb, hn⟩
    by_cases ho : y = a.one
    · exact Or.inl ho
    right
    have hd : a.D y := by
      by_contra h
      exact hn (Or.inl ⟨hb, h, ho⟩)
    by_contra h
    have hall (p : P) (hi : a.hand p = i) (hp : a.assignment p = some y) :
        ∃ v, a.released (a.request p) y v := by
      by_contra hnone
      exact h ⟨a.request p, hi, ⟨p, rfl, hp⟩, fun v hv => hnone ⟨v, hv⟩⟩
    obtain ⟨t, ht, hclear⟩ := a.common_stage hall
    refine hn (Or.inr ⟨hd, t, fun hl => ?_⟩)
    obtain ⟨p, _, hi, hp, hbad⟩ := ((a.live_iff _ _ _).mp hl).2.2 ht
    exact hbad (hclear p hi hp)
  · rintro (rfl | ⟨q, rfl, hy, hn⟩)
    · exact ⟨a.oneBelow, fun h => h.elim (fun h' => h'.2.2 rfl)
        (fun h' => a.oneOutside h'.1)⟩
    · have hl (t : T) : a.live t (a.side q) y := a.assigned_survives hy fun v _ => hn v
      have hd := ((a.live_iff _ _ _).mp (hl (a.layer y))).1
      refine ⟨a.within y hd, ?_⟩
      rintro (h | ⟨_, t, h⟩)
      · exact h.2.1 hd
      · exact h (hl t)

end Plan

end

end OrdinalRecursion.Allocation
