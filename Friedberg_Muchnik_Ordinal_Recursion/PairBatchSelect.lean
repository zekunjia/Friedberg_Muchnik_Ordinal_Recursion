module

public import Friedberg_Muchnik_Ordinal_Recursion.PairBatchCause
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : Operation β} {V : Display β}
  {L : Single.LiveMap β} {O : Omissions β} {P : Single.Instruction β} {C A : Single.Checked β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

variable {D : Machine h l E T Rq U} {Γ : Type (u+1)} {v : Scope Γ (Obj β)}
  {f g m p : Γ → Obj β}

def Hit (D : Machine h l E T Rq U) (x j u : Obj β) :=
  ∃ i y, Gives D (Eval.pair i (fst x)) (snd x) j u y

def Ban (D : Machine h l E T Rq U) (Rs : Operation β) (V : Display β) (x j u : Obj β) :=
  ∃ i y t, Gives D (Eval.pair i (fst x)) (snd x) j u y ∧ Cut (c β) t ∧
    Cause D Rs V (fst x) (snd x) j y t

def Select (D : Machine h l E T Rq U) (Rs : Operation β) (V : Display β) (z H χ S : Obj β) :=
  ∃ M N, Grid true (Hit D) (Eval.pair z H) (fst (prep H)) χ M ∧
    Grid false (Ban D Rs V) (Eval.pair z H) (fst (prep H)) χ N ∧ S = meet M N

theorem hit_native (D : Machine h l E T Rq U) : Native3 Mem (Hit D) := by
  have args := @Term.coord (Obj β) 3
  have x := (args 0).lift.lift
  have j := (args 1).lift.lift
  have u := (args 2).lift.lift
  have i := (Term.last (v := (coords (α := Obj β) 3))).lift
  have y := (Term.last (v := (Bind (coords (α := Obj β) 3))))
  exact (Single.Native5_simple (gives_native D)
    (Eval.simple_pair i.simple (simple_fst x.simple)) (simple_snd x.simple)
      j.simple u.simple y.simple).ex.ex

theorem ban_native (D : Machine h l E T Rq U) (e : Presentation E)
    (s : RegularScale β T) (pg : Programs h Rq Rs V) :
    Native3 Mem (Ban D Rs V) := by
  have args := @Term.coord (Obj β) 3
  have x := (args 0).lift.lift.lift
  have j := (args 1).lift.lift.lift
  have u := (args 2).lift.lift.lift
  have i := (Term.last (v := (coords (α := Obj β) 3))).lift.lift
  have y := (Term.last (v := (Bind (coords (α := Obj β) 3)))).lift
  have t := (Term.last (v := (Bind (Bind (coords (α := Obj β) 3)))))
  have a := Single.Native5_simple (gives_native D)
    (Eval.simple_pair i.simple (simple_fst x.simple)) (simple_snd x.simple) j.simple u.simple y.simple
  have b := Single.Native5_simple (cause_native D e s pg)
    (simple_fst x.simple) (simple_snd x.simple) j.simple y.simple t.simple
  exact (a.conj ((SigmaOne.matrix (Bounded.cut h (c_le h) t)).conj b)).ex.ex.ex

theorem select_strict (D : Machine h l E T Rq U) (e : Presentation E)
    (s : RegularScale β T) (pg : Programs h Rq Rs V)
    (hz : Term v f) (hH : Simple v g) (hc : Term v m) (hs : Term v p) :
    SigmaTwo Mem v (fun w => Select D Rs V (f w) (g w) (m w) (p w)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have a := (Eval.simple_pair hz.simple hH).lift.lift
  have j := (simple_fst (simple_prep hH)).lift.lift
  have M := (Term.last (v := v)).lift
  have N := Term.last (v := Bind v)
  have x := grid_strict h l true (hit_native D) a j hc.lift.lift.simple M.simple
  have y := grid_strict h l false (ban_native D e s pg) a j hc.lift.lift.simple N.simple
  have eq := hs.lift.lift.simple.eq (M.simple.meet N.simple)
  exact (x.conj (y.conj (SigmaOne.matrix eq).strict)).ex.ex

theorem select_total (D : Machine h l E T Rq U) (e : Presentation E)
    (s : RegularScale β T) (pg : Programs h Rq Rs V) (sz : Sized h E T H r χ) (z : Obj β) :
    ∃! S, Select D Rs V z H χ S := by
  have a := sz.choose_spec.2.1.cut h
  have b := above_cut s sz
  obtain ⟨M, m, u⟩ := grid_total h l true (hit_native D) a b (Eval.pair z H)
  obtain ⟨N, n, v⟩ := grid_total h l false (ban_native D e s pg) a b (Eval.pair z H)
  refine ⟨_, ⟨M, N, m, n, rfl⟩, ?_⟩
  rintro _ ⟨X, Y, f, g, rfl⟩
  rw [u X f, v Y g]

theorem Select.unpack (b : Select D Rs V z H χ S) :
    RowAt S j u ↔ (Mem j (fst (prep H)) ∧ Mem u χ ∧ ∃ i y, Gives D (Eval.pair i z) H j u y) ∧
      Mem j (fst (prep H)) ∧ Mem u χ ∧
      ¬∃ i y t, Gives D (Eval.pair i z) H j u y ∧ Cut (c β) t ∧ Cause D Rs V z H j y t := by
  obtain ⟨M, N, m, n, rfl⟩ := b
  rw [RowAt, mem_meet]
  change RowAt M j u ∧ RowAt N j u ↔ _
  rw [m.row, n.row]
  simp only [Hit, Ban, TraceSign, ↓reduceIte, fst_pair, snd_pair, Bool.false_eq_true]

theorem Select.iff (e : Presentation E) (s : RegularScale β T) (pg : Programs h Rq Rs V)
    (b : Select D Rs V z H χ S) (sz : Sized h E T H r χ) (hj : Mem j (fst (prep H)))
    (rq : Rq (prep H) j r i W) (x : Gives D (Eval.pair i z) H j u y) (hu : Mem u χ) :
    RowAt S j u ↔ ∀ t, Cut (c β) t → ¬Cause D Rs V z H j y t := by
  rw [b.unpack]
  constructor
  · exact fun m t ht a => m.2.2.2 ⟨i, y, t, x, ht, a⟩
  · intro no
    refine ⟨⟨hj, hu, i, y, x⟩, hj, hu, ?_⟩
    rintro ⟨k, w, t, g, ht, p⟩
    obtain rfl := (fst_pair k z).symm.trans (g.side e s pg sz rq)
    obtain rfl := x.unique e s pg g
    exact no t ht p

theorem Select.mem_slot (b : Select D Rs V z H χ S) (m : RowAt S j u) :
    Mem j (fst (prep H)) ∧ Mem u χ := ⟨(b.unpack.mp m).1.1, (b.unpack.mp m).1.2.1⟩

theorem Select.row_of_gives (s : RegularScale β T) (sz : Sized h E T H r χ)
    (b : Select D Rs V z H χ S) (m : RowAt S j u)
    (v : Gives D (Eval.pair i z) H j u y) : Raw D (Eval.pair i z) (record B r χ H S w) j u y := by
  obtain ⟨hχ, _, _⟩ := (sz.facts s).2.2.2
  have c := above_cut s sz
  have jj := (b.mem_slot m).1
  obtain ⟨_, _, eq⟩ := mem_toZFSet_iff.mp c
  have tr : χ.val.IsTransitive := by rw [← eq]; exact (isOrdinal_toZFSet _).isTransitive
  have f := @record_fields β r χ B S H w
  unfold Raw
  rw [f.2.1, f.2.2.1, f.2.2.2]
  exact ⟨c, tr.mem_trans jj hχ, (b.mem_slot m).2, m, v⟩

end

end OrdinalRecursion.Batch
