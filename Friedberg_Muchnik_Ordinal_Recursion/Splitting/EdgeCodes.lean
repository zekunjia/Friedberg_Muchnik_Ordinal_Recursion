module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.SuccessorLabelsLookup

namespace OrdinalRecursion.Splitting.Report.Edge

@[expose] public section

open Ordinal Order Pairing High Outer

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β}
  (d : Blocks h (kappa β)) {x y z b m j n r : Obj β} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {X Y Z : Γ → Obj β}

noncomputable def left (x : Obj β) :=
  lookup h d.width fun q => ∃ m, Mem m d.width ∧ Reads (kappa β) x q m

theorem simple_left (x : Simple v X) : Simple v (fun w => left d (X w)) :=
  Simple.lookup h (p := fun w q => ∃ m, Mem m d.width ∧ Reads (kappa β) (X w) q m)
    (Term.param _).simple ((Term.param _).simple.bex
      (d.inner.reads x.lift.lift (Term.last (v := v)).lift.simple Term.last.simple))

theorem left_eq (cx : Cut (kappa β) x) (cy : Cut (kappa β) y) :
    left d (d.inner.encode x y) = x := by
  refine lookup_eq h (D := d.width) (y := x) cx ?_ ?_
  · exact ⟨y, cy, d.inner.read cx cy⟩
  rintro z _ ⟨_, _, t⟩
  exact (t.determines (d.inner.read cx cy)).1

def Turn (b n : Obj β) := left d n = snd b

theorem bounded_turn (x : Simple v X) (y : Simple v Y) :
    Bounded Mem v (fun w => Turn d (X w) (Y w)) :=
  (simple_left d y).eq (simple_snd x)

theorem cofinal (b : Obj β) (v : d.Valid b) (n : Obj β) (c : Cut (kappa β) n) :
    ∃ t, Cut (kappa β) t ∧ Mem n t ∧ Turn d b t := by
  obtain ⟨y, i, rfl, _, _, ci⟩ := d.of_valid v
  obtain ⟨k, ck, rfl⟩ := (cut_iff h d.a.previous.1.le i).mp ci
  obtain ⟨u, cu, rfl⟩ := (cut_iff h d.a.previous.1.le n).mp c
  have p := (kappa_limit h).succ_lt cu
  have q := d.inner.closed _ _ ck p
  let j := point h (p.trans d.a.previous.1)
  have cj : Cut (kappa β) j := (cut_point h _).mpr p
  refine ⟨_, d.inner.small ci cj, ?_, ?_⟩
  · have e := (reads_point h (ρ := kappa β) (q.trans d.a.previous.1)
      (ck.trans d.a.previous.1) (p.trans d.a.previous.1)).mpr ⟨q, rfl⟩
    rw [(d.inner.read ci cj).unique e]
    exact (point_mem h _ _).mpr ((lt_succ u).trans_le (right_le _ _))
  · rw [Turn, snd_pair, left_eq d ci cj]

noncomputable def payload (b : Obj β) := d.index (d.index (snd b))
noncomputable def key (b : Obj β) := d.argument (fst b) (payload d b)

def Code (b : Obj β) := left d (snd b) = boolObj h false ∧ Mem (key d b) (fst b)

def Side (s : Bool) (b : Obj β) :=
  left d (snd b) = boolObj h true ∧ left d (d.index (snd b)) = boolObj h s

theorem simple_payload (x : Simple v X) : Simple v (fun w => payload d (X w)) :=
  d.simple_index (d.simple_index (simple_snd x))

theorem simple_key (x : Simple v X) : Simple v (fun w => key d (X w)) :=
  d.simple_argument (simple_fst x) (simple_payload d x)

theorem bounded_code (x : Simple v X) : Bounded Mem v (fun w => Code d (X w)) :=
  ((simple_left d (simple_snd x)).eq (Term.param _).simple).conj
    ((simple_key d x).mem (simple_fst x))

theorem bounded_side (s : Bool) (x : Simple v X) : Bounded Mem v (fun w => Side d s (X w)) :=
  ((simple_left d (simple_snd x)).eq (Term.param _).simple).conj
    ((simple_left d (d.simple_index (simple_snd x))).eq (Term.param _).simple)

theorem exclusive (b : Obj β) (s : Bool) (p : Side d s b) :
    ¬ Code d b ∧ ¬ Side d (!s) b := by
  refine ⟨fun q => Bool.false_ne_true ((Short.bit_eq h _ _).mp (q.1.symm.trans p.1)), ?_⟩
  intro q
  have e := (Short.bit_eq h _ _).mp (p.2.symm.trans q.2)
  cases s <;> contradiction

end
end OrdinalRecursion.Splitting.Report.Edge
