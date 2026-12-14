module

public import Friedberg_Muchnik_Ordinal_Recursion.PairBatchFixed
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : Operation β} {V : Display β}
  {L : Single.LiveMap β} {O : Omissions β} {P : Single.Instruction β} {C A : Single.Checked β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

open Issue Issue.Engine
variable {D : Machine h l E T Rq U} {q : Obj β}

def Respond (D : Machine h l E T Rq U) (z X j Y : Obj β) :=
  ∀ y, Mem y Y ↔ ∃ i u, Raw D (Eval.pair i z) X j u y

theorem Respond.unique (a : Respond D z X j Y) (b : Respond D z X j W) : Y = W :=
  obj_ext fun _ => (a _).trans (b _).symm

theorem raw_record : Raw D z (record B r χ H S w) j u y ↔
    Cut (projectum β) χ ∧ Mem j χ ∧ Mem u χ ∧ RowAt S j u ∧ Gives D z H j u y := by
  have f := @record_fields β r χ B S H w
  unfold Raw
  rw [f.2.1, f.2.2.1, f.2.2.2]

theorem response_iff (e : Presentation E) (s : RegularScale β T) (pg : Programs h Rq Rs V)
    (sz : Sized h E T H r χ) (sel : Select D Rs V z H χ S) (rq : Rq (prep H) j r i W)
    (res : D.Result (Eval.pair i z) t q F) (tok : token q = Eval.pair H j) :
    Respond D z (record B r χ H S w) j Y ↔
      ∀ y, Mem y Y ↔ Mem y (batch h l F) ∧ ∃ u, Mem u χ ∧ RowAt S j u ∧ RowAt F u y := by
  apply forall_congr'
  intro y
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨i', u, v⟩
    obtain ⟨_, _, hu, m, g⟩ := raw_record.mp v
    obtain rfl := (fst_pair i' z).symm.trans (g.side e s pg sz rq)
    have p := (gives_iff e s pg res tok).mp g
    exact ⟨(D.batch_iff res).mpr ⟨u, (D.result_row res).mp p⟩, u, hu, m, p⟩
  · rintro ⟨_, u, _, m, p⟩
    exact ⟨i, u, sel.row_of_gives s sz m ((gives_iff e s pg res tok).mpr p)⟩

theorem response_exists (e : Presentation E) (s : RegularScale β T)
    (pg : Programs h Rq Rs V) (sz : Sized h E T H r χ) (sel : Select D Rs V z H χ S)
    (hj : Mem j (fst (prep H))) (rq : Rq (prep H) j r i W) :
    ∃! Y, Respond D z (record B r χ H S w) j Y := by
  obtain ⟨t, q, F, res, tok, _⟩ := result_for D z sz hj rq e
  obtain ⟨Y, m⟩ := Bounded.separate
    (p := fun y => ∃ u, Mem u χ ∧ RowAt S j u ∧ RowAt F u y)
    ((Term.param χ).simple.bex ((Bounded.rowAt (.param S) (.param j) .last).conj
      (Bounded.rowAt (.param F) .last (Term.coord 0).lift))) (batch h l F)
  have a : Respond D z (record B r χ H S w) j Y :=
    (response_iff e s pg sz sel rq res tok).mpr m
  exact ⟨Y, a, fun _ b => b.unique a⟩

theorem Respond.nocause (sel : Select D Rs V z H χ S)
    (resp : Respond D z (record B r χ H S w) j Y) (m : Mem y Y) :
    ∀ t, Cut (c β) t → ¬Cause D Rs V z H j y t := by
  obtain ⟨i, u, a⟩ := (resp y).mp m
  obtain ⟨_, _, _, r, g⟩ := raw_record.mp a
  exact fun t ht c => (sel.unpack.mp r).2.2.2 ⟨i, y, t, g, ht, c⟩

theorem Respond.small (e : Presentation E) (s : RegularScale β T) (pg : Programs h Rq Rs V)
    (sz : Sized h E T H r χ) (sel : Select D Rs V z H χ S)
    (hj : Mem j (fst (prep H))) (rq : Rq (prep H) j r i W)
    (resp : Respond D z (record B r χ H S w) j Y) :
    Y.val ⊆ W.val ∧ ∃ F, InjectionTable Y χ F := by
  obtain ⟨t, q, F, res, tok, cnt, req, _⟩ := result_for D z sz hj rq e
  have info := (response_iff e s pg sz sel rq res tok).mp resp
  have sub (y) (m : Mem y Y) : Mem y (batch h l F) := ((info y).mp m).1
  obtain ⟨X, v, _⟩ := D.values (Eval.pair i z) t (D.starts_info res.1).1
  constructor
  · intro a m
    have r := (mem_meet.mp (D.batch_pool res v (sub (objOfMem (y := Y) m) m)).2.1).1
    rw [req] at r
    exact r
  · have g := D.batch_injection res
    rw [cnt] at g
    exact ⟨_, fun x hx => g.1 _ (sub x hx), fun x hx y hy => g.2 _ (sub x hx) _ (sub y hy)⟩

end

end OrdinalRecursion.Batch
