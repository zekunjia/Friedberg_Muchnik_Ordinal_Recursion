module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PartialBoundGraphs
public import Friedberg_Muchnik_Ordinal_Recursion.Display.Cutoffs

@[expose] public section

namespace OrdinalRecursion.Splitting.PartialBound

open Ordinal Order Eval High Cutoff Transfinite

universe u
variable {β δ ρ : Ordinal.{u}} {G : Obj β} {f : Ordinal.{u} → Ordinal.{u}}

def Above (G b : Obj β) := ∀ z, Mem z G → Mem (snd z) b

def First (G b : Obj β) := Above G b ∧ ∀ x, Mem x b → ¬ Above G x

theorem first_bounded {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {g b : Γ → Obj β}
    (u : Term v g) (t : Term v b) : Bounded Mem v (fun w => First (g w) (b w)) := by
  have a := Bounded.ball u ((simple_snd Term.last.simple).mem t.lift.simple)
  have m := Bounded.ball u.lift ((simple_snd Term.last.simple).mem
    (Term.last (v := v)).lift.simple)
  exact a.conj (.ball t m.neg)

variable (h : IsSuccLimit β) (g : StrictMap β (kappa β) (projectum β) f) (a : δ < kappa β)

theorem above_iff (r : Prefix (Graph (kappa β) f) (point h (a.trans_le g.dom)) G)
    (hr : ρ < projectum β) :
    Above G (point h (hr.trans_le g.cod)) ↔ ∀ i < δ, f i < ρ := by
  constructor
  · intro b i hi
    have y := g.maps i (hi.trans a)
    let x := point h (hi.trans (a.trans_le g.dom))
    let v := point h (y.trans_le g.cod)
    have e : Mem (pair x v) G := (r.2 _).2
      ⟨x, (point_mem h _ _).2 hi, v, ⟨i, hi.trans a, rfl, rfl⟩, rfl⟩
    have m := b _ e
    rw [snd_pair] at m
    exact (point_mem h _ _).1 m
  · intro b z m
    obtain ⟨x, c, y, ⟨i, _, e, u⟩, rfl⟩ := (r.2 _).1 m
    rw [snd_pair]
    have d : i < δ := toZFSet_mem_toZFSet_iff.1
      (show i.toZFSet ∈ δ.toZFSet by rw [e]; exact c)
    exact mem_toZFSet_iff.2 ⟨_, b i d, u⟩

theorem first_iff (r : Prefix (Graph (kappa β) f) (point h (a.trans_le g.dom)) G)
    (hr : ρ < projectum β) :
    First G (point h (hr.trans_le g.cod)) ↔ upper f δ = ρ := by
  constructor
  · rintro ⟨b, l⟩
    have le := upper_min ((above_iff h g a r hr).1 b)
    apply le.lt_or_eq.resolve_left
    intro ht
    exact l _ ((point_mem h _ _).2 ht)
      ((above_iff h g a r (ht.trans hr)).2 (at_upper g a.le))
  · rintro rfl
    refine ⟨(above_iff h g a r hr).2 (at_upper g a.le), ?_⟩
    intro x hx b
    obtain ⟨i, hi, rfl⟩ := (cut_iff h (hr.trans_le g.cod).le x).1 hx
    exact hi.not_ge (upper_min ((above_iff h g a r (hi.trans hr)).1 b))

theorem upper_strict (h : IsSuccLimit β) (g : StrictMap β (kappa β) (projectum β) f) :
    StrictMap β (kappa β) (projectum β) (upper f) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have s := prefix_strict h g.strict (g.total h)
  have u := prefix_total h g.strict (g.total h) (.inr (by
    rintro i y _ ⟨j, hj, _, e⟩
    exact mem_toZFSet_iff.2 ⟨_, g.maps _ hj, e⟩))
  refine ⟨g.dom, g.cod, fun _ => upper_small h g, ?_⟩
  have t := @Term.coord (Obj β) 2
  have d := (Bounded.cut h g.dom (t 0)).conj (Bounded.cut h g.cod (t 1))
  have m := (s.apply (t 0).lift .last).conj
    (SigmaOne.matrix (first_bounded .last (t 1).lift)).strict
  refine ((SigmaOne.matrix d).strict.conj m.ex).congr ?_
  intro w
  constructor
  · rintro ⟨⟨x, y⟩, A, r, b⟩
    obtain ⟨i, hi, xi⟩ := (cut_iff h g.dom _).1 x
    obtain ⟨j, hj, yj⟩ := (cut_iff h g.cod _).1 y
    dsimp only at r b
    rw [xi] at r
    rw [yj] at b
    have e := (first_iff h g hi r hj).1 b
    exact ⟨i, hi, congrArg Subtype.val xi.symm, by rw [e]; exact congrArg Subtype.val yj.symm⟩
  · rintro ⟨i, hi, xi, yi⟩
    have sm := upper_small h g hi
    have x : w 0 = point h (hi.trans_le g.dom) := Subtype.ext xi.symm
    have y : w 1 = point h (sm.trans_le g.cod) := Subtype.ext yi.symm
    obtain ⟨A, r, _⟩ := u _ ((cut_point h (hi.trans_le g.dom)).2 hi)
    change (Cut _ (w 0) ∧ Cut _ (w 1)) ∧ ∃ A, Prefix (Graph (kappa β) f) (w 0) A ∧ First A (w 1)
    rw [x, y]
    exact ⟨⟨(cut_point h _).2 hi, (cut_point h _).2 sm⟩, A, r,
      (first_iff h g hi r sm).2 rfl⟩

theorem increasing_cofinal (h : IsSuccLimit β) :
    ∃ f, StrictMap β (kappa β) (projectum β) f ∧ MonotoneOn f (Set.Iio (kappa β)) ∧
      ∀ j < projectum β, ∃ i < kappa β, j ≤ f i := by
  obtain ⟨g, m, c⟩ := strict_cofinal_map h
  exact ⟨_, PartialBound.upper_strict h m, Cutoff.upper_mono m, Cutoff.upper_cofinal h c m⟩

theorem bounded_kappa (h : IsSuccLimit β)
    (g : StrictMap β δ (kappa β) f) (hd : δ < kappa β) :
    ∃ b < kappa β, ∀ i < δ, f i < b := by
  obtain ⟨u, s, m, c⟩ := PartialBound.increasing_cofinal h
  obtain ⟨t, ht, v⟩ := (s.comp h g).bounded h hd
  obtain ⟨b, hb, q⟩ := c t ht
  exact ⟨b, hb, fun i hi => lt_of_not_ge fun ge => (v i hi).not_ge
    (q.trans (m hb (g.maps _ hi) ge))⟩

end OrdinalRecursion.Splitting.PartialBound
