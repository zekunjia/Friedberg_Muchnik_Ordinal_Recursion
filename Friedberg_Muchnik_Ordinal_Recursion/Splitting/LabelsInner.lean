module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LabelsCoding
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PredictionTransfer
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Prediction

namespace OrdinalRecursion.Splitting.Report

@[expose] public section

open Ordinal Order Pairing High

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β}

structure Inner (h : IsSuccLimit β) (ρ : Ordinal.{u}) where
  t : Alphabet h ρ
  large : kappa β < ρ
  le : ρ ≤ theta β
  many : ρ < theta β ∨ LimitOfCardinals β ρ
  scope : Prediction.ScopeData β
  F : Obj β
  p : Prediction.Table h scope F

namespace Inner

variable (u : Inner h ρ) {x y a b : Obj β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {X Y Z : Γ → Obj β}

noncomputable def raw (b : Obj β) :=
  lookup h (Prediction.carrier h u.scope) (RowAt u.F b)

theorem simple_raw (a : Simple v X) : Simple v (fun w => u.raw (X w)) :=
  Simple.lookup h (p := fun w => RowAt u.F (X w)) (Term.param _).simple
    ((Eval.simple_pair a.lift Term.last.simple).mem (Term.param _).simple)

theorem raw_eq (c : Cut ρ b) (p : RowAt u.F b x) : u.raw b = x := by
  have cx : Cut (theta β) b := toZFSet_subset_toZFSet_iff.mpr u.le c
  exact lookup_eq h ((u.p.row cx).mp p).1 p (fun _ _ t => (u.p.total cx).unique t p)

noncomputable def side (b : Obj β) := fst (u.raw b)
noncomputable def mark (b : Obj β) := fst (snd (u.raw b))
noncomputable def data (b : Obj β) := snd (snd (u.raw b))

theorem simple_side (a : Simple v X) : Simple v (fun w => u.side (X w)) := simple_fst (u.simple_raw a)
theorem simple_mark (a : Simple v X) : Simple v (fun w => u.mark (X w)) :=
  simple_fst (simple_snd (u.simple_raw a))
theorem simple_data (a : Simple v X) : Simple v (fun w => u.data (X w)) :=
  simple_snd (simple_snd (u.simple_raw a))

noncomputable def key (b : Obj β) := lookup h (point h u.t.card.1)
  (fun j => ∃ d, Mem d (Eval.tag h 2) ∧ Reads ρ (u.mark b) d j)

theorem simple_key (a : Simple v X) : Simple v (fun w => u.key (X w)) :=
  Simple.lookup h (p := fun w j => ∃ d, Mem d (Eval.tag h 2) ∧ Reads ρ (u.mark (X w)) d j)
    (Term.param _).simple ((Term.param _).simple.bex
      (u.t.reads (u.simple_mark a).lift.lift Term.last.simple
        (Term.last (v := v)).lift.simple))

theorem key_eq (d : Bool) (c : Cut ρ x)
    (e : u.mark b = u.t.encode (boolObj h d) x) : u.key b = x := by
  unfold key
  rw [e]
  have r := u.t.read (u.t.bit d) c
  refine lookup_eq h (y := x) (D := point h u.t.card.1) c ?_ ?_
  · exact ⟨boolObj h d, Long.Labels.bit_tag h d, r⟩
  rintro z _ ⟨_, _, t⟩
  exact (t.determines r).2

def Kind (d : Bool) (b : Obj β) : Prop :=
  u.raw b = Eval.triple (u.side b) (u.mark b) (u.data b) ∧
    Reads ρ (u.mark b) (boolObj h d) (u.key b)

def Side (s : Bool) (b : Obj β) := u.Kind false b ∧ u.side b = boolObj h s

def Predicts (i : Bool) (b x y : Obj β) := Mem (u.t.entry i x y) (u.data b)

theorem bounded_kind (d : Bool) (a : Simple v X) :
    Bounded Mem v (fun w => u.Kind d (X w)) :=
  ((u.simple_raw a).eq (Eval.simple_pair (u.simple_side a)
    (Eval.simple_pair (u.simple_mark a) (u.simple_data a)))).conj
      (u.t.reads (u.simple_mark a) (Term.param _).simple (u.simple_key a))

theorem bounded_side (s : Bool) (a : Simple v X) :
    Bounded Mem v (fun w => u.Side s (X w)) :=
  (u.bounded_kind false a).conj ((u.simple_side a).eq (Term.param _).simple)

theorem bounded_predicts (i : Bool) (a : Simple v X) (b : Simple v Y) (c : Simple v Z) :
    Bounded Mem v (fun w => u.Predicts i (X w) (Y w) (Z w)) :=
  (u.t.simple_entry i b c).mem (u.simple_data a)

theorem exclusive (b : Obj β) (s : Bool) (m : u.Side s b) :
    ¬ u.Kind true b ∧ ¬ u.Side (!s) b := by
  constructor
  · intro q
    exact Bool.false_ne_true ((Short.bit_eq h _ _).mp (m.1.2.determines q.2).1)
  · intro q
    have e := (Short.bit_eq h _ _).mp (m.2.symm.trans q.2)
    cases s <;> contradiction

theorem hit (d s : Bool) (j : Obj β) (cj : Cut ρ j)
    (V : Bool → Obj β → Obj β → Prop) (r : ∀ i, StrictGraph Mem (V i)) :
    ∃ b, Cut ρ b ∧ u.Kind d b ∧ u.side b = boolObj h s ∧ u.key b = j ∧
      ∀ a n, Mem a b → Cut (kappa β) n → ∀ i, u.Predicts i b a n ↔ V i a n := by
  have w := (omega0_le_of_isSuccLimit (kappa_limit h)).trans_lt u.large
  obtain ⟨ν, t, k, lim, cl, p, Z, e, eq⟩ :=
    u.p.hit_strict u.t.card w u.le u.many (Long.Labels.bit_tag h s)
      (u.t.small (u.t.bit d) cj) u.large (u.t.strict_message r)
  let b := point h p
  have c : Cut ρ b := (cut_point h _).mpr t
  have row := u.raw_eq c e
  have side : u.side b = boolObj h s := by rw [side, row, Eval.triple, fst_pair]
  have mark : u.mark b = u.t.encode (boolObj h d) j := by
    rw [mark, row, Eval.triple, snd_pair, fst_pair]
  have data : u.data b = Z := by rw [data, row, Eval.triple, snd_pair, snd_pair]
  have key := u.key_eq d cj mark
  refine ⟨b, c, ⟨?_, ?_⟩, side, key, ?_⟩
  · rw [row, side, mark, data]
  · rw [mark, key]
    exact u.t.read (u.t.bit d) cj
  intro a n ha hn i
  have na : Cut ν n := toZFSet_subset_toZFSet_iff.mpr k.le hn
  have ub := u.t.entry_lt cl t.le (omega0_le_of_isSuccLimit lim) i ha na
  rw [Predicts, data, eq, and_iff_right ub]
  exact u.t.message_iff i (toZFSet_subset_toZFSet_iff.mpr t.le ha)
    (toZFSet_subset_toZFSet_iff.mpr t.le na)

end Inner

end
end OrdinalRecursion.Splitting.Report
