module

public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.FinishValue

@[expose] public section

namespace OrdinalRecursion.Schedule.Finish

open Order Ordinal ZFSet Pairing Decision

universe u
variable {β μ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {F I H : Obj β} {k : StrictCofinalityIndex β}

structure Pattern (h : IsSuccLimit β) (F : Obj β) (k : StrictCofinalityIndex β) : Prop where
  single : ∀ j i t, Event h F j t → Event h F i t → j = i
  separated : ∀ j, j < k → ∀ s t, s < t → Event h F j s → Event h F j t →
    ∃ v, v < t ∧ Later h F j s v

structure Tags (h : IsSuccLimit β) (I : Obj β)
    (k : StrictCofinalityIndex β) (μ : Ordinal.{u}) : Prop where
  total : ∀ j, j < k → ∃ a, a.val < μ ∧ RowAt I (obj h j) (obj h a)
  inj : ∀ i j, i < k → j < k → ∀ a b,
    RowAt I (obj h i) (obj h a) → RowAt I (obj h j) (obj h b) → (i = j ↔ a = b)
  closed : ClosedPairs μ
  limit : IsSuccLimit μ

theorem NextAt.single {j t v u : StrictCofinalityIndex β}
    (a : NextAt h F j t v) (b : NextAt h F j t u) :
    v = u := by
  exact le_antisymm (le_of_not_gt fun lt => a.2 ⟨u, lt, b.1⟩)
    (le_of_not_gt fun lt => b.2 ⟨v, lt, a.1⟩)

theorem Equations.total (e : Equations h l F I H) (g : Tags h I k μ)
    (j : StrictCofinalityIndex β) (hj : j < k) (t : StrictCofinalityIndex β) (a : Event h F j t) :
    ∃ y : StrictCofinalityIndex β, y.val < μ ∧ Value h l H j t y := by
  induction j using WellFoundedLT.induction generalizing t with
  | ind j ih =>
    obtain ⟨b, hb, r⟩ := g.total j hj
    suffices ∃ d : StrictCofinalityIndex β, d.val < μ ∧ Rest h l F H j t d by
      obtain ⟨d, hd, u⟩ := this
      exact ⟨(stageClock h l).pair b d, g.closed _ _ hb hd,
        (e j t _).2 ⟨a, b, r, d, rfl, u⟩⟩
    by_cases t' : ∃ v, Later h F j t v
    · obtain ⟨v, w, min⟩ := wellFounded_lt.has_min {v | Later h F j t v} t'
      have n : NextAt h F j t v := ⟨w, by rintro ⟨u, lt, hu⟩; exact min u hu lt⟩
      obtain ⟨i, hi, s⟩ := n.1.2
      obtain ⟨y, hy, z⟩ := ih i hi (hi.trans hj) v s
      exact ⟨next h y, g.limit.succ_lt hy, .inr ⟨v, n, i, hi, s, y, z, rfl⟩⟩
    exact ⟨start h, g.limit.pos, .inl ⟨rfl, t'⟩⟩

theorem Equations.single (e : Equations h l F I H) (g : Tags h I k μ)
    (p : Pattern h F k) (j : StrictCofinalityIndex β) (hj : j < k) (t y z : StrictCofinalityIndex β)
    (a : Value h l H j t y) (b : Value h l H j t z) : y = z := by
  induction j using WellFoundedLT.induction generalizing t y z with
  | ind j ih =>
    obtain ⟨_, u, hu, d, rfl, r⟩ := (e _ _ _).1 a
    obtain ⟨_, v, hv, f, rfl, s⟩ := (e _ _ _).1 b
    obtain rfl := (g.inj _ _ hj hj _ _ hu hv).1 rfl
    apply congrArg
    rcases r with ⟨rfl, no⟩ | ⟨v, n, i, hi, iv, x, xv, rfl⟩
    · rcases s with ⟨rfl, _⟩ | ⟨v, n, _⟩
      · rfl
      · exact (no ⟨v, n.1⟩).elim
    rcases s with ⟨_, no⟩ | ⟨w, m, o, _, ow, y, yw, rfl⟩
    · exact (no ⟨v, n.1⟩).elim
    obtain rfl := n.single m
    obtain rfl := p.single i o v iv ow
    exact congrArg (next h) (ih i hi (hi.trans hj) _ _ _ xv yw)

theorem Equations.injective (e : Equations h l F I H) (g : Tags h I k μ)
    (p : Pattern h F k) (j : StrictCofinalityIndex β) (hj : j < k)
    (i : StrictCofinalityIndex β) (hi : i < k)
    (s t y : StrictCofinalityIndex β) (a : Value h l H j s y) (b : Value h l H i t y) : s = t := by
  induction j using WellFoundedLT.induction generalizing i s t y with
  | ind j ih =>
    obtain ⟨as', u, hu, d, rfl, r⟩ := (e _ _ _).1 a
    obtain ⟨bt, v, hv, f, eq, q⟩ := (e _ _ _).1 b
    obtain ⟨rfl, rfl⟩ := (pair_eq h l _ _ _ _).1 eq
    obtain rfl := (g.inj _ _ hj hi _ _ hu hv).2 rfl
    rcases r with ⟨rfl, no⟩ | ⟨v, n, r, hr, _, x, z, rfl⟩
    · rcases q with ⟨_, none⟩ | ⟨_, _, _, _, _, w, _, eq⟩
      · rcases lt_trichotomy s t with lt | he | lt
        · obtain ⟨v, _, w⟩ := p.separated _ hj _ _ lt as' bt
          exact (no ⟨_, w⟩).elim
        · exact he
        · obtain ⟨v, _, w⟩ := p.separated _ hj _ _ lt bt as'
          exact (none ⟨_, w⟩).elim
      · exact ((lt_succ w.val).not_ge (le_of_eq
          (congrArg Subtype.val eq.symm) |>.trans zero_le)).elim
    rcases q with ⟨eq, _⟩ | ⟨w, m, o, ho, _, z', e', eq⟩
    · exact ((lt_succ x.val).not_ge (le_of_eq
        (congrArg Subtype.val eq) |>.trans zero_le)).elim
    obtain rfl : x = z' := Subtype.ext (succ_injective (congrArg Subtype.val eq))
    obtain rfl := ih _ hr (hr.trans hj) _ (ho.trans hj) _ _ _ z e'
    rcases lt_trichotomy s t with lt | he | lt
    · obtain ⟨u, hu, q⟩ := p.separated _ hj _ _ lt as' bt
      exact (n.2 ⟨u, hu.trans m.1.1, q⟩).elim
    · exact he
    · obtain ⟨u, hu, q⟩ := p.separated _ hj _ _ lt bt as'
      exact (m.2 ⟨u, hu.trans n.1.1, q⟩).elim

end OrdinalRecursion.Schedule.Finish
