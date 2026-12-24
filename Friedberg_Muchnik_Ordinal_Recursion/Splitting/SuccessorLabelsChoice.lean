module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.SuccessorLabelsData

namespace OrdinalRecursion.Splitting.Report.Blocks

@[expose] public section

open Ordinal Order Pairing High Outer

universe u

variable {β μ : Ordinal.{u}} {h : IsSuccLimit β} (d : Blocks h μ)
  {x y z b m j n r : Obj β} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {X Y Z : Γ → Obj β} {V : Bool → Obj β → Obj β → Prop}

theorem simple_apply {P : Obj β → Obj β → Prop} (p : StrictGraph Mem P)
    (a : Simple v X) (b : Simple v Y) : SigmaTwo Mem v (fun w => P (X w) (Y w)) := by
  refine SigmaTwo.subst_simple p (f := fun w => ![X w, Y w]) ?_
  rintro _ ⟨i, rfl⟩
  refine Fin.cases a (fun j => ?_) i
  exact Fin.cases b (fun k => Fin.elim0 k) j

def Event (V : Bool → Obj β → Obj β → Prop) (i : Bool) (w n : Obj β) :=
  ∃ x a, Cut (theta β) x ∧ Cut μ a ∧ w = d.outer.encode x a ∧ V i (Eval.pair x a) n

theorem event_strict (s : ∀ i, StrictGraph Mem (V i)) (i : Bool) :
    StrictGraph Mem (d.Event V i) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have x := (Term.last (v := coords (α := Obj β) 2)).lift
  have a := Term.last (v := Bind (coords (α := Obj β) 2))
  have w := (@Term.coord (Obj β) 2 0).lift.lift
  have n := (@Term.coord (Obj β) 2 1).lift.lift
  have p := simple_apply (s i) (Eval.simple_pair x.simple a.simple) n.simple
  exact ((SigmaOne.matrix (Bounded.cut h d.a.card.1.le x)).strict.conj
    ((SigmaOne.matrix (Bounded.cut h d.a.previous.1.le a)).strict.conj
      ((SigmaOne.matrix (w.simple.eq (d.outer.simple_encode x.simple a.simple))).strict.conj
        p))).ex.ex

theorem event_iff (i : Bool) (cx : Cut (theta β) x) (ca : Cut μ b) :
    d.Event V i (d.outer.encode x b) n ↔ V i (Eval.pair x b) n := by
  constructor
  · rintro ⟨u, v, tu, tv, p, q⟩
    have t : ∀ z : Obj β, Cut μ z → Cut (theta β) z := fun _ a =>
      toZFSet_subset_toZFSet_iff.mpr d.a.smaller.le a
    obtain ⟨rfl, rfl⟩ := d.outer.inj cx (t _ ca) tu (t _ tv) p
    exact q
  · exact fun q => ⟨x, b, cx, ca, rfl, q⟩

noncomputable def item (i : Bool) (x n : Obj β) : Obj β :=
  d.outer.entry i (d.outer.encode (fst x) (snd x)) n

theorem item_simple (i : Bool) (x : Simple v X) (n : Simple v Y) :
    Simple v (fun w => d.item i (X w) (Y w)) :=
  d.outer.simple_entry i (d.outer.simple_encode (simple_fst x) (simple_snd x)) n

theorem choose_box (cj : Cut (theta β) j) (s : ∀ i, StrictGraph Mem (V i)) :
    ∃ y m Z q, Cut (theta β) y ∧ Mem d.width y ∧ Mem j y ∧ Cut μ m ∧
      Outer.Value d.L y m Z ∧ Cut μ q ∧ Outer.Value d.I y j q ∧
      ∀ x n, Mem x d.box → Mem (fst x) y → Cut (kappa β) n →
        ∀ i, Mem (d.item i x n) Z ↔ V i x n := by
  obtain ⟨j', tj, rfl⟩ := (cut_iff h d.a.card.1.le j).mp cj
  obtain ⟨k, tk, u⟩ := d.predict _ (d.outer.strict_message (d.event_strict s))
  obtain ⟨y, gy, q⟩ := d.sys.closed_unbounded.unbounded _ (max_lt tj tk)
  obtain ⟨m, Z, g, f⟩ := u y gy ((le_max_right _ _).trans_lt q)
  let Y := point h (gy.2.1.trans d.a.card.1)
  have c : Cut (theta β) Y := (cut_point h _).mpr gy.2.1
  have jY := (point_mem h (tj.trans d.a.card.1) (gy.2.1.trans d.a.card.1)).mpr
    ((le_max_left _ _).trans_lt q)
  obtain ⟨r, v⟩ := d.fam.inj_total _ _ c jY
  refine ⟨Y, m, Z, r, c, (point_mem h _ _).mpr gy.1, jY, (d.fam.list_domain _ _ _ g).2.1, g,
    (d.fam.inj_domain _ _ _ v).2.2, v, ?_⟩
  intro x n px xy cn i
  obtain ⟨a, b, rfl, ca, cb⟩ := productObj_iff.mp px
  rw [fst_pair] at xy
  have cl := (d.sys.hull_at_good gy).closed
  have tb : Cut y b := toZFSet_subset_toZFSet_iff.mpr gy.1.le cb
  have tn : Cut y n := toZFSet_subset_toZFSet_iff.mpr (d.small.trans gy.1.le) cn
  have t := d.outer.within cl gy.2.1.le xy tb
  have e := d.outer.entry_lt cl gy.2.1.le (d.a.infinite.trans gy.1.le) i t tn
  rw [item, fst_pair, snd_pair, f, and_iff_right e,
    d.outer.message_iff i (toZFSet_subset_toZFSet_iff.mpr gy.2.1.le t)
      (toZFSet_subset_toZFSet_iff.mpr gy.2.1.le tn), d.event_iff i ca cb]

theorem choose (cj : Cut (theta β) j) (s : ∀ i, StrictGraph Mem (V i)) :
    ∃ y m Z q, Cut (theta β) y ∧ Mem d.width y ∧ Mem j y ∧ Cut μ m ∧
      Outer.Value d.L y m Z ∧ Cut μ q ∧ Outer.Value d.I y j q ∧
      ∀ x n, d.Valid x → Mem (fst x) y → Cut (kappa β) n → ∀ i, Mem (d.item i x n) Z ↔ V i x n := by
  obtain ⟨y, m, Z, q, cy, ly, jY, cm, list, cq, inj, p⟩ := d.choose_box cj s
  exact ⟨y, m, Z, q, cy, ly, jY, cm, list, cq, inj, fun x n v => p x n v.1⟩

end
end OrdinalRecursion.Splitting.Report.Blocks
