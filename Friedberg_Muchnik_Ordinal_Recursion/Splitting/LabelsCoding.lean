module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.EventCodes
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Fields

namespace OrdinalRecursion.Splitting.Report

@[expose] public section

open Ordinal Order ZFSet Pairing High

universe u

variable {β ρ δ : Ordinal.{u}} {h : IsSuccLimit β}

structure Alphabet (h : IsSuccLimit β) (ρ : Ordinal.{u}) : Prop where
  card : MCardinal β ρ
  infinite : ω ≤ ρ

namespace Alphabet

variable (t : Alphabet h ρ) {x y a b : Obj β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {X Y Z : Γ → Obj β}

include t

theorem bit (i : Bool) : Cut ρ (boolObj h i) := Long.bit_cut h t.infinite i

theorem closed : ClosedPairs ρ := fun _ _ => code_lt_cardinal h t.card t.infinite

noncomputable def encode (x y : Obj β) : Obj β :=
  lookup h (point h t.card.1) fun z => Reads ρ z x y

theorem reads (x : Simple v X) (y : Simple v Y) (z : Simple v Z) :
    Bounded Mem v (fun w => Reads ρ (X w) (Y w) (Z w)) :=
  simple_matrix (p := Reads ρ) (bounded_reads h t.card.1 (.coord 0) (.coord 1) (.coord 2)) x y z

theorem simple_encode (x : Simple v X) (y : Simple v Y) :
    Simple v (fun w => t.encode (X w) (Y w)) :=
  Simple.lookup h (Term.param (point h t.card.1)).simple (t.reads Term.last.simple x.lift y.lift)

theorem read (hx : Cut ρ x) (hy : Cut ρ y) : Reads ρ (t.encode x y) x y := by
  obtain ⟨a, m, rfl⟩ := (cut_iff h t.card.1.le x).mp hx
  obtain ⟨b, n, rfl⟩ := (cut_iff h t.card.1.le y).mp hy
  have r := t.closed _ _ m n
  have q := (reads_point h (ρ := ρ) (r.trans t.card.1) (m.trans t.card.1)
    (n.trans t.card.1)).mpr ⟨r, rfl⟩
  rw [encode, lookup_eq h ((point_mem h _ _).mpr r) q (fun _ _ p => p.unique q)]
  exact q

theorem within (cl : ClosedPairs δ) (le : δ ≤ ρ) (hx : Cut δ x) (hy : Cut δ y) :
    Cut δ (t.encode x y) := by
  obtain ⟨a, m, rfl⟩ := (cut_iff h (le.trans t.card.1.le) x).mp hx
  obtain ⟨b, n, rfl⟩ := (cut_iff h (le.trans t.card.1.le) y).mp hy
  have r := cl _ _ m n
  have q := (reads_point h (ρ := ρ) ((r.trans_le le).trans t.card.1)
    ((m.trans_le le).trans t.card.1) ((n.trans_le le).trans t.card.1)).mpr
      ⟨r.trans_le le, rfl⟩
  rw [encode, lookup_eq h ((point_mem h _ _).mpr (r.trans_le le)) q (fun _ _ p => p.unique q)]
  exact (cut_point h _).mpr r

theorem small (hx : Cut ρ x) (hy : Cut ρ y) : Cut ρ (t.encode x y) :=
  t.within t.closed le_rfl hx hy

theorem inj (ha : Cut ρ a) (hb : Cut ρ b) (hx : Cut ρ x) (hy : Cut ρ y)
    (e : t.encode a b = t.encode x y) : a = x ∧ b = y := by
  have r := t.read ha hb
  rw [e] at r
  exact r.determines (t.read hx hy)

noncomputable def entry (i : Bool) (x y : Obj β) := t.encode (boolObj h i) (t.encode x y)

theorem simple_entry (i : Bool) (x : Simple v X) (y : Simple v Y) :
    Simple v (fun w => t.entry i (X w) (Y w)) :=
  t.simple_encode (Term.param _).simple (t.simple_encode x y)

theorem entry_lt (cl : ClosedPairs δ) (le : δ ≤ ρ) (w : ω ≤ δ)
    (i : Bool) (hx : Cut δ x) (hy : Cut δ y) : Cut δ (t.entry i x y) :=
  t.within cl le (Long.bit_cut h w i) (t.within cl le hx hy)

theorem entry_inj {i j : Bool} (ha : Cut ρ a) (hb : Cut ρ b) (hx : Cut ρ x) (hy : Cut ρ y)
    (e : t.entry i a b = t.entry j x y) : i = j ∧ a = x ∧ b = y := by
  obtain ⟨k, m⟩ := t.inj (t.bit _) (t.small ha hb) (t.bit _) (t.small hx hy) e
  exact ⟨(Short.bit_eq h _ _).mp k, t.inj ha hb hx hy m⟩

def message (V : Bool → Obj β → Obj β → Prop) (z : Obj β) : Prop :=
  ∃ i x y, Cut ρ x ∧ Cut ρ y ∧ z = t.entry i x y ∧ V i x y

theorem strict_message {V : Bool → Obj β → Obj β → Prop}
    (u : ∀ i, StrictGraph Mem (V i)) : StrictPredicate Mem (t.message V) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have e (i : Bool) : StrictPredicate Mem
      (fun z => ∃ x y, Cut ρ x ∧ Cut ρ y ∧ z = t.entry i x y ∧ V i x y) := by
    have x := (Term.last (v := coords (α := Obj β) 1)).lift
    have y := Term.last (v := Bind (coords (α := Obj β) 1))
    have z := (@Term.coord (Obj β) 1 0).lift.lift
    exact ((SigmaOne.matrix (Bounded.cut h t.card.1.le x)).strict.conj
      ((SigmaOne.matrix (Bounded.cut h t.card.1.le y)).strict.conj
        ((SigmaOne.matrix (z.simple.eq (t.simple_entry i x.simple y.simple))).strict.conj
          ((u i).apply x y)))).ex.ex
  refine (SigmaTwo.disj (e false) (e true)).congr ?_
  intro w
  constructor
  · exact fun q => q.elim (fun m => ⟨false, m⟩) (fun m => ⟨true, m⟩)
  · rintro ⟨i, m⟩
    cases i
    · exact .inl m
    · exact .inr m

theorem message_iff {V : Bool → Obj β → Obj β → Prop}
    (i : Bool) (hx : Cut ρ x) (hy : Cut ρ y) :
    t.message V (t.entry i x y) ↔ V i x y := by
  constructor
  · rintro ⟨j, a, b, ha, hb, e, q⟩
    obtain ⟨rfl, rfl, rfl⟩ := t.entry_inj hx hy ha hb e
    exact q
  · exact fun p => ⟨i, x, y, hx, hy, rfl, p⟩

end Alphabet

end
end OrdinalRecursion.Splitting.Report
