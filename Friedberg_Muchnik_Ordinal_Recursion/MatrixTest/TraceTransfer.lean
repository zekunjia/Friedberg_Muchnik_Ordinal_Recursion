module

public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.NativeRegular
public import Friedberg_Muchnik_Ordinal_Recursion.Hull.CollapsedListing

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet Hull MatrixTest

universe u
variable {β δ μ : Ordinal.{u}} {H : Set (Obj β)} {n : ℕ}

theorem SmallListing.height_lt (h : IsSuccLimit β) (u : Uniformization β)
    (hm : μ < projectum β) (l : SmallListing μ (height H)) : height H < β := by
  refine (height_le H h).lt_of_ne ?_
  intro eq
  rw [eq] at l
  obtain ⟨E, ne, d, s, t⟩ := l
  exact hm.not_ge (projectum_le_of_listing h u (hm.le.trans (projectum_le h))
    ne d s (fun _ _ => t _))

namespace MatrixTest

def RestrictedTest (e : RudExpr (n + 3)) (a : Fin n → Obj β) (b x : Obj β) : Prop :=
  ∃ z : Obj β, Mem z b ∧ (e.evalObj (args z x x a)).val ≠ ∅

theorem restricted_bounded (h : IsSuccLimit β) (e : RudExpr (n + 3))
    (a : Fin n → Obj β) (b : Obj β) :
    Bounded Mem (coords 1) (fun w => RestrictedTest e a b (w 0)) := by
  let data := fun w : (Fin 1 → Obj β) × Obj β => args w.2 (w.1 0) (w.1 0) a
  have hs : ∀ i, Simple (Bind (coords 1)) (fun w => data w i) := by
    intro i
    refine Fin.cases Term.last.simple (fun j => ?_) i
    refine Fin.cases (Term.coord 0).lift.simple (fun k => ?_) j
    refine Fin.cases (Term.coord 0).lift.simple (fun k => ?_) k
    exact (Term.param (a k)).simple
  have test : Bounded Mem (Bind (coords 1)) (fun w => (e.evalObj (data w)).val ≠ ∅) := by
    refine ((e.simple hs).eq (Term.param (ops h).empty).simple).neg.congr ?_
    intro w
    exact not_congr ⟨fun t => congrArg Subtype.val t, fun t => Subtype.ext t⟩
  exact (Term.param b).simple.bex test

theorem separate_on_fixed (h : IsSuccLimit β) (hd : Hull H)
    (hh : height H < β) (hd' : δ < β)
    (fix : ∀ x : Obj β, Cut δ x → x ∈ Fixed H)
    (e : RudExpr (n + 3)) (a : Fin n → H) :
    Internal (fun x => Cut δ x ∧ Holds e (fun i => (a i).val) x x) := by
  let b : Obj β := ⟨collapsed H, by
    rw [hd.condensation h, ← C_eq_S hd.height_limit]
    exact (C_mem_S h).2 hh⟩
  let f := hd.imageObj h
  let c := fun i => f (a i)
  obtain ⟨y, hy⟩ := (restricted_bounded h e c b).separate
    (p := RestrictedTest e c b) (point h hd')
  refine ⟨y, fun x => ?_⟩
  rw [hy]
  apply and_congr_right
  intro t
  obtain ⟨hx, eq⟩ := fix x t
  have xf : f ⟨x, hx⟩ = x := Subtype.ext eq
  have tr := transfer_obj hd e a ⟨x, hx⟩ ⟨x, hx⟩ f (fun _ => rfl)
  rw [xf] at tr
  exact tr

end MatrixTest

theorem ordinal_trace_of_uniformization (h : IsSuccLimit β) (l : CofBelow β)
    (u : Uniformization β) : OrdinalTrace β := by
  intro δ ht P p
  have n : Native2 Mem (fun x _ => P x) := p.apply (.coord 0)
  obtain ⟨m, e, a, eq⟩ := represent h n
  have eq' : P = fun x => Holds e a x x := funext fun x => congrFun (congrFun eq x) x
  rw [eq']
  obtain ⟨μ, hm, lt, om, mc⟩ := l.cardinal_above h u ht
  have lim := mc.isSuccLimit h om
  have cl : ClosedPairs μ := fun _ _ => Pairing.code_lt_cardinal h mc om
  obtain ⟨H, hd, seed, ha, list⟩ := small_hull_parameters h u mc.1 lim cl a
  refine separate_on_fixed h hd (list.height_lt h u hm) (lt.trans mc.1) ?_
    e (fun i => ⟨a i, ha i⟩)
  intro x hx
  apply fixed_base (S_transitive μ) seed
  obtain ⟨i, hi, rfl⟩ := (cut_iff h (lt.trans mc.1).le x).1 hx
  exact (toZFSet_mem_S lim).mpr (hi.trans lt)

end OrdinalRecursion
