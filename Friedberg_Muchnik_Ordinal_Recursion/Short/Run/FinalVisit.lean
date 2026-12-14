module

public import Friedberg_Muchnik_Ordinal_Recursion.Priority.Short
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.FinishCollection
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Run.FinalBirth
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Run.FinalRows

@[expose] public section

namespace OrdinalRecursion.Short.Run

open Order Ordinal Schedule Priority Addresses

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β} {B : Base h l}
  {R : Run β} {A : Bool → Obj β → Prop} {a b c t u n m q : StrictCofinalityIndex β}
  {U V W Z : Obj β}

noncomputable def data (B : Base h l) (R : Run β) :
    ShortData (Obj β) (StrictCofinalityIndex β) where
  ledger := R.ledger
  address := Domain h (kappa β)
  row := B.row
  rowOf := rowOf h
  clock := stageClock h l
  auxiliary := second
  enabled := B.Enabled
  decode := B.Decode
  matrix := B.mat
  group := first
  side := Base.side h
  code := B.descriptor
  born := fun b => R.Birth B (B.owner b) b b
  owner := B.owner
  visited := B.Primary
  marker := R.marker
  primary := B.Primary
  finish := fun b => R.finish (B.owner b) b

theorem visit_iff : (R.data B).Visit a q n m ↔ B.Visit a q n m := by
  change B.Enabled a n ∧
    (stageClock h l).Slots ((stageClock h l).pair
      ((stageClock h l).pair (first a) (second a)) q) n m ↔ _
  rw [show (stageClock h l).pair (first a) (second a) = a from pair_split a]
  rfl

namespace Local

variable (p : Local B R A)
include p

theorem injury_iff : (R.data B).Injury a t ↔ R.Injury a t := by
  constructor
  · rintro ⟨b, U, V, f, lt⟩
    exact ⟨B.owner b, b, U, V, f, lt⟩
  · rintro ⟨x, b, U, V, f, lt⟩
    obtain rfl := (p.born_of_finish f).2.1
    exact ⟨b, U, V, f, lt⟩

theorem index_eq : (R.data B).AtIndex = R.Index := by
  funext j a t
  apply propext
  constructor
  · rintro ⟨b, U, V, f, eq⟩
    exact ⟨B.owner b, b, U, V, f, eq⟩
  · rintro ⟨x, b, U, V, f, eq⟩
    obtain rfl := (p.born_of_finish f).2.1
    exact ⟨b, U, V, f, eq⟩

theorem collection (a : StrictCofinalityIndex β) (e : (R.data B).Enrolled a) :
    GroupCollection (R.data B).AtIndex ((R.data B).group a) := by
  obtain ⟨n, on⟩ := e
  have cap : (first a).val < B.plan.length := (on n le_rfl).1
  obtain ⟨H⟩ := p.history
  rw [p.index_eq]
  refine Histories.collection h l H B.plan (first a) cap ?_ ?_ ?_
  · rintro j r t ⟨x, b, U, V, f, rfl, rfl⟩
    obtain ⟨⟨_, m, v, _⟩, _⟩ := p.reserve _ _ _ _ _ f
    exact ⟨m, v.reserve_eq, v.1.2⟩
  · rintro i j a b t ⟨x, c, U, V, f, rfl, _⟩ ⟨y, d, W, Z, g, rfl, _⟩
    exact congrArg first (p.unique _ _ _ _ _ _ _ _ _ f g)
  · rintro j u s t st ⟨x, b, U, V, f, rfl, rfl⟩ ⟨y, c, W, Z, g, eq, eq'⟩
    have yx : y = x :=
      (show (stageClock h l).pair (first y) (second y) = y from pair_split y).symm.trans
        ((congrArg₂ (stageClock h l).pair eq eq').trans (pair_split x))
    subst y
    obtain ⟨v, sv, vt, z, d, P, N, r, lt⟩ := p.erased f g st
    exact ⟨v, sv, vt, first z, second z, lt, z, d, P, N, r, rfl, rfl⟩

theorem inspection (v : (R.data B).Visit a q n m) :
    ∃ b, b ≤ n ∧ ((R.data B).born b ∧ (R.data B).owner b = a) ∧
      ∀ t, b < t → t < n → ¬ (R.data B).Injury a t := by
  obtain ⟨b, e⟩ := choose_birth R (a := a) (t := n) (B := B) ⟨q, m, visit_iff.mp v⟩
  have eq := e.2.1.owner
  have u := p.at_birth e
  refine ⟨b, e.1, ⟨?_, eq⟩, fun t bt tn g => e.2.2.1 t bt tn (p.injury_iff.mp g)⟩
  change R.Birth B (B.owner b) b b
  rwa [eq]

theorem reserved (f : R.finish (B.owner b) b m U V) :
    (R.data B).born b ∧ (∃ n, b ≤ n ∧ (R.data B).Slot b n m U V ∧
      R.ledger.Pass Mem (!Base.side h (first (B.owner b))) n U V ∧
      ∀ x, ¬ R.ledger.response (!Base.side h (first (B.owner b))) n x) ∧
    (∃ x, Mem x (B.row (R.marker b)) ∧ R.ledger.response (Base.side h (first (B.owner b))) m x) ∧
      ∀ x, ¬ R.ledger.response (!Base.side h (first (B.owner b))) m x := by
  obtain ⟨⟨q, n, v, e, _, ⟨⟨w, d, comp⟩, test⟩, none⟩, hit, clear, _⟩ :=
    p.reserve _ _ _ _ _ f
  exact ⟨p.at_birth e, ⟨n, e.1, ⟨q, w, visit_iff.mpr v, d, comp⟩, test, none⟩, hit, clear⟩

theorem try_slot (birth : (R.data B).born b) (bt : b ≤ t)
    (live : ∀ v, b < v → v < t → ¬ (R.data B).Injury ((R.data B).owner b) v)
    (free : ∀ v, v < t → ∀ W Z, ¬ (R.data B).finish b v W Z)
    (slot : (R.data B).Slot b t m U V) (pass : R.ledger.Pass Mem (!(R.data B).source b) t U V) :
    (∃ x, Mem x U ∧ R.ledger.response (!(R.data B).source b) t x) ∨
      (R.data B).finish b m U V := by
  have e := Birth.later (show R.Birth B (B.owner b) b b from birth) bt
    (fun v bv vt q => live v bv vt (p.injury_iff.mpr q))
  obtain ⟨q, w, visit, d, comp⟩ := slot
  exact p.attempt _ q t m b U V (visit_iff.mp visit) e (p.unfinished e free)
    ⟨⟨w, d, comp⟩, pass⟩

theorem protect_primary (f : R.finish a b m U V) (mt : m < t) (pt : B.Primary t)
    {x : Obj β} (hx : Mem x U) : ¬ R.ledger.response (!Base.side h (first a)) t x := by
  intro action
  obtain ⟨r, hr, lt⟩ := p.primary t pt _ x action
  obtain ⟨⟨q, n, v, _⟩, _⟩ := p.reserve _ _ _ _ _ f
  have less := (p.marked t pt n (v.adjacent.1.trans mt)).1 v.primary
  exact p.protect _ _ _ _ _ f n q v t mt x hx r hr (less.trans lt) action

theorem protect_reserve (f : R.finish a b m U V) (g : R.finish c u t W Z)
    (mt : m < t) (gt : first a < first c) {x : Obj β} (hx : Mem x U) :
    ¬ R.ledger.response (!Base.side h (first a)) t x := by
  intro action
  obtain ⟨⟨q, n, v, _⟩, _⟩ := p.reserve _ _ _ _ _ f
  obtain ⟨y, d, P, N, finish, _, row⟩ := p.other t (p.reserve _ _ _ _ _ g).2.2.2 _ x action
  obtain rfl := p.unique _ _ _ _ _ _ _ _ _ g finish
  obtain ⟨birth, _, _, live⟩ := p.born_of_finish finish
  have pd : B.Primary d := ⟨_, birth.2.1⟩
  have md : m < d := by
    rcases lt_trichotomy m d with lt | rfl | lt
    · exact lt
    · exact (p.no_finish pd f).elim
    · exact (live m lt mt ⟨a, b, U, V, f, gt⟩).elim
  have less := (p.marked d pd n (v.adjacent.1.trans md)).1 v.primary
  exact p.protect _ _ _ _ _ f n q v t mt x hx (R.marker d) row less action

end Local
end OrdinalRecursion.Short.Run

end
