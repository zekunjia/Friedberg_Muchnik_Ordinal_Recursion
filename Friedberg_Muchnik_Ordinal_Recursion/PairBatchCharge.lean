module

public import Friedberg_Muchnik_Ordinal_Recursion.PairBatchRanks
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : Operation β} {V : Display β}
  {L : Single.LiveMap β} {O : Omissions β} {P : Single.Instruction β} {C A : Single.Checked β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

open OrderType Issue Issue.Engine
variable {D : Machine h l E T Rq U} {q v s Y' : Obj β}

def Charge (D : Machine h l E T Rq U) (Rs : Operation β) (V : Display β)
    (z B r i W k t v y : Obj β) :=
  (t = point h (l.1.trans (l.proper h)) ∧
    ∃ X, V B k X ∧ OrderType.Index (clip h l X) y v) ∨
  ∃ X Y, Rs B k r i X ∧ D.Lives z i t Y ∧ OrderType.Index (meet (meet W X) Y) y v

theorem charge_native (D : Machine h l E T Rq U) (pg : Programs h Rq Rs V)
    (z B r i W : Obj β) : Native4 Mem (Charge D Rs V z B r i W) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have args := @Term.coord (Obj β) 4
  have k := (args 0).lift.lift
  have t := (args 1).lift.lift
  have v := (args 2).lift.lift
  have y := (args 3).lift.lift
  have X := (Term.last (v := (coords (α := Obj β) 4))).lift
  have Y := (Term.last (v := (Bind (coords (α := Obj β) 4))))
  have rs := pg.restraint.apply (.param B) k (.param r) (.param i) X
  have live := D.live_map.native.apply (.param z) (.param i) t Y
  have idx := Simple.index h l (((Term.param W).simple.meet X.simple).meet Y.simple) y.simple v.simple
  have ov := (rs.conj (live.conj (SigmaOne.matrix idx))).ex.ex
  have showX := pg.display.apply (.param B) (args 0).lift .last
  have val := Simple.index h l (Term.last.simple.meet (Term.param (point h (l.proper h))).simple)
    (args 3).lift.simple (args 2).lift.simple
  have endTime := Bounded.eq (R := Mem) (args 1) (.param (point h (l.1.trans (l.proper h))))
  exact ((SigmaOne.matrix endTime).conj (showX.conj (SigmaOne.matrix val)).ex).disj ov

theorem Charge.unique (pg : Programs h Rq Rs V) (ok : Prepared B) (hr : Cut (d β) r)
    (hk : Mem k (fst B)) (a : Charge D Rs V z B r i W k t v x)
    (b : Charge D Rs V z B r i W k t v y) : x = y := by
  have impossible : ∀ Y, ¬ D.Lives z i (point h (l.1.trans (l.proper h))) Y := by
    intro Y live
    exact (lt_irrefl _) ((cut_point h _).mp (D.live_map.time _ _ _ _ live))
  rcases a with ⟨eq, X, vis, idx⟩ | ⟨X, Y, rs, live, idx⟩ <;>
    rcases b with ⟨eq', X', vis', idx'⟩ | ⟨X', Y', rs', live', idx'⟩
  · obtain rfl := pg.display_unique _ _ _ _ ok hk vis vis'
    exact idx.injective h l idx'
  · exact (impossible _ (eq ▸ live')).elim
  · exact (impossible _ (eq' ▸ live)).elim
  · obtain ⟨_, rfl⟩ := pg.restraint_unique _ _ _ _ _ _ _ ok hk hr rs rs'
    obtain rfl := (D.live_map.total z i t (D.live_map.time _ _ _ _ live)).unique live live'
    exact idx.injective h l idx'

def Charged (D : Machine h l E T Rq U) (Rs : Operation β) (V : Display β)
    (z B r i W F a u : Obj β) :=
  ∃ m k t v y, Mem k (fst B) ∧ Reads (projectum β) a m v ∧ Reads (projectum β) m k t ∧
    Charge D Rs V z B r i W k t v y ∧ RowAt F u y

theorem charged_native (D : Machine h l E T Rq U) (pg : Programs h Rq Rs V)
    (z B r i W F : Obj β) : Native2 Mem (Charged D Rs V z B r i W F) := by
  have args := @Term.coord (Obj β) 2
  have a := (args 0).lift.lift.lift.lift.lift
  have u := (args 1).lift.lift.lift.lift.lift
  have m := (Term.last (v := (coords (α := Obj β) 2))).lift.lift.lift.lift
  have k := (Term.last (v := (Bind (coords (α := Obj β) 2)))).lift.lift.lift
  have t := (Term.last (v := (Bind (Bind (coords (α := Obj β) 2))))).lift.lift
  have v := (Term.last (v := (Bind (Bind (Bind (coords (α := Obj β) 2)))))).lift
  have y := (Term.last (v := (Bind (Bind (Bind (Bind (coords (α := Obj β) 2)))))))
  have slot := Bounded.mem (R := Mem) k (.param (fst B))
  have rank := bounded_reads h (l.proper h) a m v
  have key := bounded_reads h (l.proper h) m k t
  have charge := (charge_native D pg z B r i W).apply k t v y
  have row := Bounded.rowAt (.param F) u y
  exact ((SigmaOne.matrix slot).conj ((SigmaOne.matrix rank).conj
    ((SigmaOne.matrix key).conj (charge.conj (SigmaOne.matrix row))))).ex.ex.ex.ex.ex

theorem charged_unique (pg : Programs h Rq Rs V) (ok : Prepared B) (hr : Cut (d β) r)
    (res : D.Result (Eval.pair i z) s q F) :
    ∀ a u v, Charged D Rs V z B r i W F a u → Charged D Rs V z B r i W F a v → u = v := by
  rintro _ _ _ ⟨_, _, _, _, _, hk, c, g, p, row⟩ ⟨_, _, _, _, _, _, c', g', p', row'⟩
  obtain ⟨rfl, rfl⟩ := c.determines c'
  obtain ⟨rfl, rfl⟩ := g.determines g'
  exact (D.assigned_inj ((D.result_row res).mp row) ((D.result_row res).mp row')).mpr
    (p.unique pg ok hr hk p')

theorem least_cause (fix : Fixed D Rs V C A z) (gen : Genuine h l E C A z H)
    (res : D.Result (Eval.pair i z) s q F) (eq : token q = Eval.pair H j)
    (m : Mem y (batch h l F)) (bad : ∃ t, Cut (c β) t ∧ Cause D Rs V z H j y t) :
    ∃ t, Cut (c β) t ∧ Cause D Rs V z H j y t ∧ ∀ X, D.Lives z i t X → Mem y X := by
  let I := {t | Cut (c β) t ∧ Cause D Rs V z H j y t}
  obtain ⟨t, ⟨ht, p⟩, mn⟩ := (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf).has_min I bad
  refine ⟨t, ht, p, ?_⟩
  rintro _ ⟨X, v, rfl⟩
  refine D.batch_survival res m v ?_
  intro u hu
  have hc : Cut (c β) u := (isOrdinal_toZFSet _).isTransitive.mem_trans hu ht
  rw [snd_pair, eq, fix.at_notice hc]
  exact fun e => e.elim (fun a => a.2 gen) (fun b => mn u ⟨hc, b⟩ hu)

end

end OrdinalRecursion.Batch
