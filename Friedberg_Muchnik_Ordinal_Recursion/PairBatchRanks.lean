module

public import Friedberg_Muchnik_Ordinal_Recursion.PairBatchAccount
public import Friedberg_Muchnik_Ordinal_Recursion.PairBlockers
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : Operation β} {V : Display β}
  {L : Single.LiveMap β} {O : Omissions β} {P : Single.Instruction β} {C A : Single.Checked β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

open OrderType
variable {D : Machine h l E T Rq U} {μ η : Ordinal.{u}}

def Shortfall (D : Machine h l E T Rq U) (Rs : Operation β)
    (z B r i W k t a : Obj β) : Prop :=
  ∃ X Y, Rs B k r i X ∧ D.Lives z i t Y ∧ ¬LongEnough (meet (meet W X) Y) a

theorem shortfall_native (D : Machine h l E T Rq U) (pg : Programs h Rq Rs V)
    (z B r i W : Obj β) : Native3 Mem (Shortfall D Rs z B r i W) := by
  have args := @Term.coord (Obj β) 3
  have k := (args 0).lift.lift
  have t := (args 1).lift.lift
  have a := (args 2).lift.lift
  have X := (Term.last (v := (coords (α := Obj β) 3))).lift
  have Y := (Term.last (v := (Bind (coords (α := Obj β) 3))))
  have rs := pg.restraint.apply (.param B) k (.param r) (.param i) X
  have live := D.live_map.native.apply (.param z) (.param i) t Y
  have test := Simple.longEnough h l (((Term.param W).simple.meet X.simple).meet Y.simple) a.simple
  exact (rs.conj (live.conj (SigmaOne.matrix test.neg))).ex.ex

theorem rank_bound (D : Machine h l E T Rq U) (pg : Programs h Rq Rs V)
    (z r i W : Obj β) (hp : μ < projectum β) (mc : MCardinal β μ)
    (hw : ω ≤ μ) (reg : NativeRegular β μ) (hc : c β < μ) (he : η < μ)
    (shape : fst B = point h (he.trans mc.1)) (ok : Prepared B) (hr : Cut (d β) r) :
    ∃ ξ < μ, ∀ k, Mem k (fst B) → ∀ t X Y, Rs B k r i X → D.Lives z i t Y →
      ¬LongEnough (meet (meet W X) Y) (point h mc.1) →
      ∀ y v, OrderType.Index (meet (meet W X) Y) y v → Cut ξ v := by
  have lim := mc.isSuccLimit h hw
  obtain ⟨a, ha, f⟩ := bound_rectangle h l (he.trans hp) (hc.trans hp) hp.le lim.pos
    (reg _ (code_lt_cardinal h mc hw he hc)) (shortfall_native D pg z B r i W)
  obtain ⟨ξ, hξ, rfl⟩ := (cut_iff h mc.1.le _).mp ha
  refine ⟨ξ, hξ, ?_⟩
  intro k hk t X Y rs live bad y v idx
  have small := lim.succ_lt (lt_of_not_ge ((longEnough_iff h l _).not.mp bad))
  have ce : Cut η k := by rw [shape] at hk; exact hk
  have ct := D.live_map.time _ _ _ _ live
  obtain ⟨a, ma, X', Y', rs', live', fail⟩ := f _ ce _ ct
    ⟨point h (small.trans mc.1), (cut_point h _).mpr small, X, Y, rs, live,
      (longEnough_iff h l _).not.mpr (not_le.mpr (lt_succ _))⟩
  obtain ⟨_, rfl⟩ := pg.restraint_unique _ _ _ _ _ _ _ ok hk hr rs rs'
  obtain rfl := (D.live_map.total z i t ct).unique live live'
  obtain ⟨δ, hd, rfl⟩ := (cut_iff h (hξ.trans mc.1).le a).mp ma
  have lt := lt_of_not_ge ((longEnough_iff h l _).not.mp fail)
  exact toZFSet_subset_toZFSet_iff.mpr (lt.trans hd).le ((index_range h l).mp ⟨y, idx⟩)

end

end OrdinalRecursion.Batch
