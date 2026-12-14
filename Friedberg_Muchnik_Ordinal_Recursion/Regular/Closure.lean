module

public import Friedberg_Muchnik_Ordinal_Recursion.High.Objects
public import Friedberg_Muchnik_Ordinal_Recursion.NativeRun.Recursion
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.PartialBounds

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order
open High (snd snd_pair simple_snd simple_matrix)

universe u
variable {β : Ordinal.{u}} {E : Obj β → Obj β → Prop}

def LocallyBounded (E : Obj β → Obj β → Prop) : Prop :=
  ∀ δ < projectum β, ∃ a < projectum β,
    ∀ x y, Cut δ x → Cut (projectum β) y → E x y → Cut a y

namespace RegularClosure

variable {V : Obj β → Obj β → Prop} {P : Obj β → Obj β → Obj β → Prop}
  {z D : Obj β}

def Upper (P : Obj β → Obj β → Obj β → Prop) (z D L H Y : Obj β) : Prop :=
  Mem z Y ∧ ∀ r, Mem r H → Mem (snd r) Y ∧
    ∀ x, Mem x (snd r) → ∀ y, Mem y D → ∀ w, Mem w L → ¬ P x y w ∨ Mem y Y

def Step (V : Obj β → Obj β → Prop) (P : Obj β → Obj β → Obj β → Prop)
    (z D : Obj β) : ObjRel4 β := fun _ i H Y =>
  ∃ L, V i L ∧ Mem Y D ∧ Upper P z D L H Y ∧ ∀ u, Mem u Y → ¬ Upper P z D L H u

theorem upper_bounded (b : Matrix3 P) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
    {L H Y : Γ → Obj β} (l : Simple v L) (g : Simple v H) (s : Simple v Y) :
    Bounded Mem v (fun w => Upper P z D (L w) (H w) (Y w)) := by
  have r := (Term.last (v := v)).simple
  have x := (Term.last (v := Bind v)).simple
  have y := (Term.last (v := Bind (Bind v))).simple
  have t := simple_matrix b x.lift.lift y.lift Term.last.simple
  have m := t.neg.disj (y.lift.mem s.lift.lift.lift.lift)
  exact ((Term.param z).simple.mem s).conj (g.ball
    (((simple_snd r).mem s.lift).conj ((simple_snd r).ball
      ((Term.param D).simple.ball (l.lift.lift.lift.ball m)))))

theorem step_native (b : Matrix3 P) (e : Native2 Mem V) :
    Native4 Mem (Step V P z D) := by
  have t := @Term.coord (Obj β) 4
  have L := Term.last (v := coords (α := Obj β) 4)
  have a := upper_bounded (z := z) (D := D) b L.simple (t 2).lift.simple (t 3).lift.simple
  have g := upper_bounded (z := z) (D := D) b L.lift.simple (t 2).lift.lift.simple Term.last.simple
  exact ((e.apply (t 1).lift L).conj (.matrix ((Bounded.mem (t 3).lift (.param D)).conj
    (a.conj (.ball (t 3).lift g.neg))))).ex

variable {h : IsSuccLimit β}

theorem step_single (v : Exhaustion h V) (e : D.val = (projectum β).toZFSet) :
    NativeRun.Single (Step V P z D) := by
  rintro _ i _ _ Y U ⟨L, a, m, u, f⟩ ⟨T, b, n, w, g⟩
  obtain rfl := (v.total i (v.domain _ _ a)).unique a b
  have y : Cut (projectum β) Y := by unfold Cut; rw [← e]; exact m
  have t : Cut (projectum β) U := by unfold Cut; rw [← e]; exact n
  obtain ⟨j, hj, rfl⟩ := (cut_iff h (projectum_le h) _).1 y
  obtain ⟨l, hl, rfl⟩ := (cut_iff h (projectum_le h) _).1 t
  rcases lt_trichotomy j l with lt | rfl | lt
  · exact (g _ ((point_mem h _ _).2 lt) u).elim
  · rfl
  · exact (f _ ((point_mem h _ _).2 lt) w).elim

theorem step_total (hc : sigmaOneCof β < projectum β) (hd : projectumCof β = projectum β)
    (v : Exhaustion h V) (b : Matrix3 P) (spec : ∀ x y, E x y ↔ ∃ w, P x y w)
    (loc : LocallyBounded E) (e : D.val = (projectum β).toZFSet) (hz : Mem z D) :
    NativeRun.Total (Step V P z D) := by
  intro q i H a
  have single := step_single (P := P) (z := z) v e
  have n := step_native (z := z) (D := D) b v.native
  have val : Native2 Mem (NativeRun.Value (Step V P z D) q) :=
    (NativeRun.value_native h n).apply (.param q) (.coord 0) (.coord 1)
  obtain ⟨δ, he, bd⟩ := regular_partial_bound h hd hc val
    (fun _ _ _ _ _ _ f g => f.unique single g)
  obtain ⟨α, ha, bound⟩ := loc δ he
  obtain ⟨L, l, _⟩ := v.total i a.2.1
  have mem (x : Obj β) : Mem x D ↔ Cut (projectum β) x := by unfold Mem Cut; rw [e]
  obtain ⟨j, hj, z'⟩ := (cut_iff h (projectum_le h) z).1 ((mem z).1 hz)
  let S := {u : Ordinal.{u} | ∃ hu : u < projectum β,
    Upper P z D L H (point h (hu.trans_le (projectum_le h)))}
  have ne : S.Nonempty := by
    let u := max (succ j) (max δ α)
    have hu : u < projectum β := max_lt ((projectum_limit h).succ_lt hj) (max_lt he ha)
    have lt : j < u := (lt_succ _).trans_le (le_max_left _ _)
    have δu : δ ≤ u := (le_max_left _ _).trans (le_max_right _ _)
    have αu : α ≤ u := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨u, hu, z'.symm ▸ (point_mem h _ _).2 lt, ?_⟩
    intro r hr
    obtain ⟨k, hk, Y, t, rfl⟩ := (a.exact single r).1 hr
    rw [snd_pair]
    have ky : Cut (projectum β) Y := by
      obtain ⟨_, _, _, _, g, _⟩ := t
      exact (mem Y).1 g
    have k' : Cut (sigmaOneCof β) k := (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans hk a.2.1
    have y := bd k Y k' ky t
    refine ⟨Ordinal.toZFSet_subset_toZFSet_iff.2 δu y, fun x hx w hw t' _ => ?_⟩
    by_cases b : P x w t'
    · have small : Cut δ x := (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans hx y
      exact .inr (Ordinal.toZFSet_subset_toZFSet_iff.2 αu
        (bound x w small ((mem _).1 hw) ((spec _ _).2 ⟨t', b⟩)))
    · exact .inl b
  obtain ⟨r, ⟨hr, g⟩, min⟩ := wellFounded_lt.has_min S ne
  refine ⟨_, L, l, (mem _).2 ((cut_point h _).2 hr), g, fun x hx t => ?_⟩
  obtain ⟨s, hs, rfl⟩ := (cut_iff h (hr.le.trans (projectum_le h)) x).1 hx
  exact min s ⟨hs.trans hr, t⟩ hs

end RegularClosure

open RegularClosure

theorem regular_closure (h : IsSuccLimit β) (hc : sigmaOneCof β < projectum β)
    (hd : projectumCof β = projectum β) (n : Native2 Mem E) (loc : LocallyBounded E)
    {θ : Ordinal.{u}} (ht : θ < projectum β) :
    ∃ δ < projectum β, θ < δ ∧ IsSuccLimit δ ∧
      ∀ x y, Cut δ x → Cut (projectum β) y → E x y → Cut δ y := by
  have pp := regular_proper h hc hd
  let D := point h pp
  let z := point h (ht.trans pp)
  have hz : Mem z D := (point_mem h _ _).2 ht
  obtain ⟨V, v⟩ := native_exhaustion h
  obtain ⟨P, b, spec⟩ := n.matrix3 h
  let A := Step V P z D
  have single : NativeRun.Single A := step_single v rfl
  have e : Native4 Mem A := step_native b v.native
  have total : NativeRun.Total A := step_total hc hd v b spec loc rfl hz
  let T := NativeRun.Value A z
  have t : Native2 Mem T := (NativeRun.value_native h e).apply (.param z) (.coord 0) (.coord 1)
  have values : TotalOn (sigmaOneCof β) T := NativeRun.values h e single total z
  have range (i Y : Obj β) (u : T i Y) : Cut (projectum β) Y := by
    obtain ⟨_, _, _, _, m, _⟩ := u
    exact m
  obtain ⟨a, ha, bound⟩ := regular_partial_bound h hd hc t
    (fun _ _ _ _ _ _ f g => f.unique single g)
  let S := {δ : Ordinal.{u} | δ < projectum β ∧
    ∀ i Y, Cut (sigmaOneCof β) i → T i Y → Cut δ Y}
  have ne : S.Nonempty := ⟨a, ha, fun i Y hi f => bound i Y hi (range _ _ f) f⟩
  obtain ⟨δ, ⟨hδ, u⟩, min⟩ := wellFounded_lt.has_min S ne
  have high : θ < δ := by
    have ci : Cut (sigmaOneCof β) (point h h.pos) := (cut_point h _).2 (sigmaOneCof_limit h).pos
    obtain ⟨Y, gy, _⟩ := values _ ci
    have lt := u _ _ ci gy
    obtain ⟨_, _, _, _, _, ⟨y, _⟩, _⟩ := gy
    exact (cut_point h _).1 ((ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans y lt)
  have cofinal (x : Obj β) (hx : Cut δ x) : ∃ i Y, Cut (sigmaOneCof β) i ∧ T i Y ∧ Mem x Y := by
    obtain ⟨ξ, hξ, rfl⟩ := (cut_iff h (hδ.trans pp).le x).1 hx
    have g : ∃ i Y, Cut (sigmaOneCof β) i ∧ T i Y ∧ ¬ Cut ξ Y := by
      by_contra! bad
      exact min ξ ⟨hξ.trans hδ, bad⟩ hξ
    obtain ⟨i, Y, hi, gy, no⟩ := g
    obtain ⟨r, hr, rfl⟩ := (cut_iff h (sigmaOneCof_le h) i).1 hi
    have hs := (sigmaOneCof_limit h).succ_lt hr
    let k := point h (hs.trans_le (sigmaOneCof_le h))
    have hk : Cut (sigmaOneCof β) k := (cut_point h _).2 hs
    obtain ⟨U, gu, _⟩ := values _ hk
    have uRange := range _ _ gu
    refine ⟨k, U, hk, gu, ?_⟩
    obtain ⟨H, vH, _, _, _, ⟨_, upper⟩, _⟩ := gu
    have row := (vH.exact single (Eval.pair (point h (hr.trans_le (sigmaOneCof_le h))) Y)).2
      ⟨_, (point_mem h _ _).2 (lt_succ r), Y, gy, rfl⟩
    have m := (upper _ row).1
    rw [snd_pair] at m
    obtain ⟨j, hj, rfl⟩ := (cut_iff h (projectum_le h) _).1 (range _ _ gy)
    obtain ⟨l, hl, rfl⟩ := (cut_iff h (projectum_le h) _).1 uRange
    exact (point_mem h _ _).2 ((le_of_not_gt (mt (cut_point h _).2 no)).trans_lt
      ((point_mem h _ _).1 m))
  have lim : IsSuccLimit δ := by
    refine Ordinal.isSuccLimit_iff.2 ⟨ne_of_gt (zero_le.trans_lt high),
      isSuccPrelimit_iff_succ_lt.2 ?_⟩
    intro ξ hξ
    obtain ⟨i, Y, hi, g, lt⟩ := cofinal (point h ((hξ.trans hδ).trans pp))
      ((cut_point h _).2 hξ)
    obtain ⟨j, hj, rfl⟩ := (cut_iff h (hδ.trans pp).le _).1 (u i Y hi g)
    exact (succ_le_iff.2 ((point_mem h _ _).1 lt)).trans_lt hj
  refine ⟨δ, hδ, high, lim, ?_⟩
  intro x y hx hy fx
  obtain ⟨w, hw⟩ := (spec x y).1 fx
  obtain ⟨i, Y, hi, gy, xy⟩ := cofinal x hx
  obtain ⟨j, L, a, m⟩ := v.covers w
  obtain ⟨r, hr, rfl⟩ := (cut_iff h (sigmaOneCof_le h) _).1 hi
  obtain ⟨s, hs, rfl⟩ := (cut_iff h (sigmaOneCof_le h) _).1 (v.domain _ _ a)
  have hmax := (sigmaOneCof_limit h).succ_lt (max_lt hr hs)
  let k := point h (hmax.trans_le (sigmaOneCof_le h))
  have hk : Cut (sigmaOneCof β) k := (cut_point h _).2 hmax
  obtain ⟨U, gu, _⟩ := values _ hk
  have lt := u _ _ hk gu
  obtain ⟨H, vH, B, hB, _, ⟨_, upper⟩, _⟩ := gu
  have row := (vH.exact single (Eval.pair (point h (hr.trans_le (sigmaOneCof_le h))) Y)).2
    ⟨_, (point_mem h _ _).2 ((le_max_left r s).trans_lt (lt_succ _)), Y, gy, rfl⟩
  have wB : Mem w B := v.increasing _ _ _ _ a hB
    ((point_mem h _ _).2 ((le_max_right r s).trans_lt (lt_succ _))) m
  have l := (upper _ row).2
  rw [snd_pair] at l
  have yu := (l x xy y hy w wB).resolve_left (not_not.2 hw)
  exact (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans yu lt

end OrdinalRecursion

end
