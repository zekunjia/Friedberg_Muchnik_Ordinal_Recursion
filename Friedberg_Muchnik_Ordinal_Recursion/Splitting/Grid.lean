module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Modification
public import Friedberg_Muchnik_Ordinal_Recursion.OrderType.Cardinal
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ShortTrace

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Eval Pairing

universe u
variable {β ρ : Ordinal.{u}} {A D : Obj β → Prop}

noncomputable def gridGraph (h : IsSuccLimit β) (p : ρ < β) : Obj β :=
  ⟨inverseGraph ρ, inverseGraph_mem_S h p⟩

theorem grid_row (h : IsSuccLimit β) (p : ρ < β) {i j k} (hi : i < β) (hj : j < β)
    (hk : k < β) :
    RowAt (gridGraph h p) (pair (point h hi) (point h hj)) (point h hk) ↔
      k < ρ ∧ code i j = k := by
  unfold RowAt Mem
  rw [pair_val]
  exact inverseGraph_iff.trans mem_unpairGraph_pair

theorem fixed_grid_injection (h : IsSuccLimit β) (m : MCardinal β ρ)
    (p : projectum β ≤ ρ) (c : sigmaOneCof β ≤ ρ) :
    InjectionTable (productObj (point h (p.trans_lt m.1)) (point h (c.trans_lt m.1)))
      (point h m.1) (gridGraph h m.1) := by
  have inf := (omega0_le_of_isSuccLimit (projectum_limit h)).trans p
  have t {i j k} (hi : i < β) (hj : j < β) (hk : k < β) := grid_row h m.1 hi hj hk
  constructor
  · intro x hx
    obtain ⟨a, b, rfl, ha, hb⟩ := productObj_iff.1 hx
    obtain ⟨i, hi, rfl⟩ := (cut_iff h (p.trans m.1.le) a).1 ha
    obtain ⟨j, hj, rfl⟩ := (cut_iff h (c.trans m.1.le) b).1 hb
    have v := code_lt_cardinal h m inf (hi.trans_le p) (hj.trans_le c)
    exact ⟨point h (v.trans m.1), (point_mem h _ _).2 v, (t _ _ _).2 ⟨v, rfl⟩⟩
  · intro x hx y hy z hz w hw u v
    obtain ⟨a, b, rfl, ha, hb⟩ := productObj_iff.1 hx
    obtain ⟨r, s, rfl, hr, hs⟩ := productObj_iff.1 hy
    obtain ⟨i, hi, rfl⟩ := (cut_iff h (p.trans m.1.le) a).1 ha
    obtain ⟨j, hj, rfl⟩ := (cut_iff h (c.trans m.1.le) b).1 hb
    obtain ⟨a, ha, rfl⟩ := (cut_iff h (p.trans m.1.le) r).1 hr
    obtain ⟨b, hb, rfl⟩ := (cut_iff h (c.trans m.1.le) s).1 hs
    obtain ⟨k, hk, rfl⟩ := (cut_iff h m.1.le z).1 hz
    obtain ⟨l, hl, rfl⟩ := (cut_iff h m.1.le w).1 hw
    rw [pair_eq, point_eq, point_eq, point_eq, ← ((t _ _ _).1 u).2, ← ((t _ _ _).1 v).2,
      code_inj]

theorem grid_injection (h : IsSuccLimit β) (m : MCardinal β ρ)
    (p : projectum β ≤ ρ) (c : sigmaOneCof β ≤ ρ) :
    ∃ I, InjectionTable (productObj (point h (p.trans_lt m.1)) (point h (c.trans_lt m.1)))
      (point h m.1) I := ⟨_, fixed_grid_injection h m p c⟩

theorem half_jump_on_max (h : IsSuccLimit β) (hc : sigmaOneCof β < β)
    (hp : projectum β < β) (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) :
    ∃ B, Native1 Mem B ∧ Native1 Mem (fun x => ¬ B x) ∧
      (∀ x, B x → Cut (max (projectum β) (sigmaOneCof β)) x) ∧ SameDegree B D := by
  have r : MCardinal β (max (projectum β) (sigmaOneCof β)) := by
    rcases le_total (projectum β) (sigmaOneCof β) with a | b
    · rw [max_eq_right a]
      exact sigmaOneCof_mCardinal h hc
    · rw [max_eq_left b]
      exact projectum_mCardinal h hp
  obtain ⟨_, g⟩ := grid_injection h r (le_max_left _ _) (le_max_right _ _)
  obtain ⟨R, q, eq⟩ := half_jump_grid h hc hp n m wk g
  exact ⟨R false, q.native false, (eq false).1, fun _ => q.subset false, (eq false).2⟩

theorem strict_positive_of_small (h : IsSuccLimit β) (l : CofBelow β)
    (a : Native1 Mem A) (s : ∀ P, positive A P → Small P) :
    StrictPredicate Mem (positive A) := by
  exact (strict_small_positive h l.1 a).congr fun w => and_iff_right_of_imp (s (w 0))

theorem large_positive (h : IsSuccLimit β) (l : CofBelow β) (a : Native1 Mem A)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) (q : ¬ Strong Mem A D) :
    ∃ P, positive A P ∧ ¬ Small P := by
  by_contra bad
  apply q
  apply (strong_iff_strict_positive h n m wk a).2
  apply strict_positive_of_small h l a
  exact fun P e => Classical.byContradiction fun s => bad ⟨P, e, s⟩

theorem projectum_grid (h : IsSuccLimit β) (l : CofBelow β) (a : Native1 Mem A)
    (sub : ∀ x, A x → Cut (projectum β) x)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) (q : ¬ Strong Mem A D) :
    ∃ P G, positive A P ∧ FullSupport (projectum β) P ∧
      InjectionTable (productObj (point h (l.proper h))
        (point h (l.1.trans_le (projectum_le h)))) P G := by
  obtain ⟨P, p, b⟩ := large_positive h l a n m wk q
  have below : OrderType.Below P := fun _ hx => sub _ (p (objOfMem (y := P) hx) hx)
  have eq : OrderType.length P = projectum β := by
    apply (OrderType.length_le h l P).eq_of_not_lt
    intro lt
    obtain ⟨J, g⟩ := OrderType.injection_ranks h l below
    exact b ⟨_, J, (cut_point h _).2 lt, g⟩
  obtain ⟨I, i⟩ := grid_injection h (projectum_mCardinal h (l.proper h)) le_rfl l.1.le
  obtain ⟨J, j⟩ := OrderType.inj_into h l (l.proper h)
    ((OrderType.longEnough_iff h l _).2 eq.ge)
  obtain ⟨G, g⟩ := i.compose j
  exact ⟨P, G, p, (OrderType.fullSupport_iff h l below).2 eq, g⟩

/-- In the two strict cofinality inequalities, a β-r.e. subset of β∗ not
strongly reducible to the half-jump has a fixed subset of order type β∗
on which one recursive coloring adds the half-jump to each piece degree
of every β-r.e. partition. -/
theorem modify_projectum_subset (h : IsSuccLimit β) (l : CofBelow β) (a : Native1 Mem A)
    (sub : ∀ x, A x → Cut (projectum β) x)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) (q : ¬ Strong Mem A D) :
    ∃ P R, positive A P ∧ FullSupport (projectum β) P ∧
      Partition (fun x => Mem x P) R ∧
      (∀ i, Native1 Mem (fun x => ¬ R i x) ∧ SameDegree (R i) D) ∧
      ∀ X, Partition A X →
        ∀ i, SameDegree (fun x => (X i x ∧ ¬ Mem x P) ∨ R i x) (join h D (X i)) := by
  obtain ⟨P, G, p, e, g⟩ := projectum_grid h l a sub n m wk q
  obtain ⟨R, r⟩ := modify_on_grid h (l.1.trans_le (projectum_le h)) (l.proper h) n m wk g p
  exact ⟨P, R, p, e, r⟩

theorem tag_injection (k P : Obj β) : ∃ I, InjectionTable P (tagSupport k P) I := by
  let T := tagSupport k P
  let R := fun z => ∃ x, Mem x P ∧ z = pair x (pair k x)
  have r : Bounded Mem (coords 1) (fun w => R (w 0)) := by
    have z := @Term.coord (Obj β) 1 0
    have x := Term.last (v := coords (α := Obj β) 1)
    exact (Term.param P).simple.bex (z.lift.simple.eq
      (simple_pair x.simple (simple_pair (Term.param k).simple x.simple)))
  obtain ⟨I, i⟩ := r.separate (p := R) (productObj P T)
  refine ⟨I, ?_, ?_⟩
  · intro x hx
    have t : Mem (pair k x) T := mem_tagSupport.2 ⟨x, hx, rfl⟩
    exact ⟨_, t, (i _).2 ⟨productObj_iff.2 ⟨_, _, rfl, hx, t⟩, x, hx, rfl⟩⟩
  · intro x _ y _ a _ b _ u v
    obtain ⟨_, p, _, ep⟩ := (i _).1 u
    obtain ⟨_, q, _, eq⟩ := (i _).1 v
    obtain ⟨rfl, rfl⟩ := pair_eq.1 ep
    obtain ⟨rfl, rfl⟩ := pair_eq.1 eq
    simp only [pair_eq, true_and]

theorem modify_diagonal (h : IsSuccLimit β) (hc : sigmaOneCof β < β)
    (hp : projectum β < β) (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) :
    ∃ P R, positive (diagonal h) P ∧ Partition (fun x => Mem x P) R ∧
      (∀ i, Native1 Mem (fun x => ¬ R i x) ∧ SameDegree (R i) D) ∧
      ∀ X, Partition (diagonal h) X →
        ∀ i, SameDegree (fun x => (X i x ∧ ¬ Mem x P) ∨ R i x) (join h D (X i)) := by
  let W := productObj (point h hp) (point h hc)
  have a : Native1 Mem (fun x => Mem x W) := .matrix (.mem (.coord 0) (.param W))
  obtain ⟨k, t⟩ := diagonal_tag h a
  obtain ⟨_, g⟩ := tag_injection k W
  have p : positive (diagonal h) (tagSupport k W) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_tagSupport.1 hz
    exact (t x).1 hx
  obtain ⟨R, r⟩ := modify_on_grid h hc hp n m wk g p
  exact ⟨_, R, p, r⟩

end OrdinalRecursion.Splitting
