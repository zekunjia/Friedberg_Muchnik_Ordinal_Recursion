module

public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.ShortTables

@[expose] public section

namespace OrdinalRecursion
open Order Ordinal ZFSet TableCheck

universe u
variable {β δ ρ : Ordinal.{u}} {B D : Obj β → Obj β → Prop}
  {f : Ordinal.{u} → Ordinal.{u}}

namespace Cutoff

noncomputable def upper (f : Ordinal.{u} → Ordinal.{u}) (δ : Ordinal.{u}) :=
  sInf {b | ∀ i < δ, f i < b}

theorem upper_min (a : ∀ i < δ, f i < ρ) : upper f δ ≤ ρ :=
  csInf_le (s := {b | ∀ i < δ, f i < b}) ⟨0, fun _ _ => zero_le⟩ a

theorem at_upper (g : StrictMap β (kappa β) (projectum β) f) (hd : δ ≤ kappa β) :
    ∀ i < δ, f i < upper f δ :=
  csInf_mem (s := {b | ∀ i < δ, f i < b})
    ⟨projectum β, fun _ hi => g.maps _ (hi.trans_le hd)⟩

theorem upper_small (h : IsSuccLimit β) (g : StrictMap β (kappa β) (projectum β) f)
    (hd : δ < kappa β) : upper f δ < projectum β := by
  obtain ⟨b, hb, bnd⟩ := (g.restrict h hd.le).bounded h hd
  exact (upper_min bnd).trans_lt hb

theorem upper_mono (g : StrictMap β (kappa β) (projectum β) f) :
    MonotoneOn (upper f) (Set.Iio (kappa β)) := by
  intro i _ j hj le
  exact upper_min (fun a ha => at_upper g (le_of_lt hj) _ (ha.trans_le le))

theorem upper_cofinal (h : IsSuccLimit β) (cof : ∀ j < projectum β, ∃ i < kappa β, j ≤ f i)
    (g : StrictMap β (kappa β) (projectum β) f) :
    ∀ j < projectum β, ∃ i < kappa β, j ≤ upper f i := by
  intro j hj
  obtain ⟨i, hi, b⟩ := cof j hj
  have lim := (kappa_limit h).succ_lt hi
  exact ⟨_, lim, b.trans (at_upper g lim.le i (lt_succ i)).le⟩

def Bound (d p A b : Obj β) : Prop :=
  ∀ i, Mem i d → ∀ y, Mem y p → RowAt A i y → Mem y b

def Least (d p A b : Obj β) : Prop :=
  Bound d p A b ∧ ∀ t, Mem t b → ¬ Bound d p A t

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {d p a b : Γ → Obj β}

theorem bound_bounded (d' : Term v d) (p' : Term v p) (a' : Term v a) (b' : Term v b) :
    Bounded Mem v (fun w => Bound (d w) (p w) (a w) (b w)) :=
  .ball d' (.ball p'.lift ((Bounded.rowAt a'.lift.lift
    (Term.last (v := v)).lift .last).implies (.mem .last b'.lift.lift)))

theorem least_bounded (d' : Term v d) (p' : Term v p) (a' : Term v a) (b' : Term v b) :
    Bounded Mem v (fun w => Least (d w) (p w) (a w) (b w)) :=
  (bound_bounded d' p' a' b').conj
    (.ball b' (bound_bounded d'.lift p'.lift a'.lift .last).neg)
end

variable {A C : Obj β} (h : IsSuccLimit β) (l : CofBelow β)
  (g : StrictMap β (kappa β) (projectum β) f)
  (c : ValueCertificate (Graph (kappa β) f) B D)
  (hd : δ < kappa β)

include c in
theorem bound_iff (a : Fits B D (point h (hd.trans_le g.dom)) (point h (l.proper h)) A C)
    (hr : ρ < projectum β) :
    Bound (point h (hd.trans_le g.dom)) (point h (l.proper h)) A
      (point h (hr.trans_le g.cod)) ↔ ∀ i < δ, f i < ρ := by
  have t : FunctionalOn (Graph (kappa β) f) (point h (hd.trans_le g.dom)) :=
    fun _ hx => g.total h _ (toZFSet_subset_toZFSet_iff.2 hd.le hx)
  constructor
  · intro b i hi
    have im := g.maps i (hi.trans hd)
    let x := point h (hi.trans (hd.trans_le g.dom))
    let y := point h (im.trans_le g.cod)
    have hx : Mem x (point h (hd.trans_le g.dom)) := (point_mem h _ _).2 hi
    have r := (a.exact c t x y).2 ⟨hx, i, hi.trans hd, rfl, rfl⟩
    exact (point_mem h _ _).1 (b x hx y ((point_mem h _ _).2 im) r)
  · intro b x hx y _ r
    obtain ⟨i, _, e, q⟩ := a.value c r
    have hi : i < δ := toZFSet_mem_toZFSet_iff.1
      (show i.toZFSet ∈ δ.toZFSet by rw [e]; exact hx)
    exact mem_toZFSet_iff.2 ⟨_, b i hi, q⟩

include c in
theorem least_iff (a : Fits B D (point h (hd.trans_le g.dom)) (point h (l.proper h)) A C)
    (hr : ρ < projectum β) :
    Least (point h (hd.trans_le g.dom)) (point h (l.proper h)) A
      (point h (hr.trans_le g.cod)) ↔ upper f δ = ρ := by
  constructor
  · rintro ⟨b, first⟩
    have le := upper_min ((bound_iff h l g c hd a hr).1 b)
    apply le.lt_or_eq.resolve_left
    intro lt
    have t := lt.trans hr
    exact first _ ((point_mem h _ _).2 lt)
      ((bound_iff h l g c hd a t).2 (at_upper g hd.le))
  · rintro rfl
    refine ⟨(bound_iff h l g c hd a hr).2 (at_upper g hd.le), ?_⟩
    intro x hx b
    obtain ⟨i, hi, rfl⟩ := (cut_iff h (hr.trans_le g.cod).le x).1 hx
    exact hi.not_ge (upper_min ((bound_iff h l g c hd a (hi.trans hr)).1 b))

theorem upper_strict (h : IsSuccLimit β) (l : CofBelow β)
    (g : StrictMap β (kappa β) (projectum β) f) :
    StrictMap β (kappa β) (projectum β) (upper f) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨B, D, c⟩ := g.strict.value_certificate h l
  refine ⟨g.dom, g.cod, fun _ => upper_small h g, ?_⟩
  have t := @Term.coord (Obj β) 2
  have a := Term.last (v := coords (α := Obj β) 2)
  let p := point h (l.proper h)
  have fit := rejection h c (t 0).lift.lift (.param p) a.lift .last
  have least := least_bounded (t 0).lift.lift (.param p) a.lift (t 1).lift.lift
  have body := (SigmaTwo.rejection fit).conj (SigmaOne.strict (.matrix least))
  have cut := (Bounded.cut h g.dom (t 0)).conj (Bounded.cut h g.cod (t 1))
  refine ((SigmaOne.strict (.matrix cut)).conj body.ex.ex).congr ?_
  intro w
  constructor
  · rintro ⟨⟨x, y⟩, A, C, no, b⟩
    obtain ⟨i, hi, xi⟩ := (cut_iff h g.dom _).1 x
    obtain ⟨j, hj, yj⟩ := (cut_iff h g.cod _).1 y
    dsimp only at no b
    rw [xi] at no b
    rw [yj] at b
    have e := (least_iff h l g c hi (not_not.1 no) hj).1 b
    exact ⟨i, hi, congrArg Subtype.val xi.symm, by rw [e]; exact congrArg Subtype.val yj.symm⟩
  · rintro ⟨i, hi, xi, yi⟩
    have sm := upper_small h g hi
    have x : w 0 = point h (hi.trans_le g.dom) := Subtype.ext xi.symm
    have y : w 1 = point h (sm.trans_le g.cod) := Subtype.ext yi.symm
    obtain ⟨A, C, a⟩ := exists_tables h l hi g c
    change (_ ∧ _) ∧ ∃ A C, (¬ ¬ Fits B D (w 0) p A C) ∧ Least (w 0) p A (w 1)
    rw [x, y]
    exact ⟨⟨(cut_point h _).2 hi, (cut_point h _).2 sm⟩, A, C, not_not.2 a,
      (least_iff h l g c hi a sm).2 rfl⟩

end Cutoff

theorem increasing_cofinal (h : IsSuccLimit β) (l : CofBelow β) :
    ∃ f, StrictMap β (kappa β) (projectum β) f ∧ MonotoneOn f (Set.Iio (kappa β)) ∧
      ∀ j < projectum β, ∃ i < kappa β, j ≤ f i := by
  obtain ⟨g, m, c⟩ := strict_cofinal_map h
  exact ⟨_, Cutoff.upper_strict h l m, Cutoff.upper_mono m, Cutoff.upper_cofinal h c m⟩

theorem StrictMap.bounded_kappa (h : IsSuccLimit β) (l : CofBelow β)
    (g : StrictMap β δ (kappa β) f) (hd : δ < kappa β) :
    ∃ b < kappa β, ∀ i < δ, f i < b := by
  obtain ⟨u, s, m, c⟩ := increasing_cofinal h l
  obtain ⟨t, ht, v⟩ := (s.comp h g).bounded h hd
  obtain ⟨b, hb, q⟩ := c t ht
  exact ⟨b, hb, fun i hi => lt_of_not_ge fun ge => (v i hi).not_ge
    (q.trans (m hb (g.maps _ hi) ge))⟩

end OrdinalRecursion
