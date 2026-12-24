module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.EdgeMessages

namespace OrdinalRecursion.Splitting.Report.LowEdge

@[expose] public section

open Ordinal Order High Edge

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β}
  (d : Blocks h (kappa β)) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {X Y Z : Γ → Obj β} {V R E I : Obj β → Obj β → Prop}

abbrev Vote (b a n : Obj β) := Edge.Vote d b a n

abbrev Prior (b a n : Obj β) := Edge.Prior d b a n

def Error (b j n : Obj β) := Edge.Error d b j (d.inner.encode (boolObj h false) n)

def Index (b t r : Obj β) := Edge.Error d b t (d.inner.encode (boolObj h true) r)

theorem bounded_vote (b : Simple v X) (x : Simple v Y) (n : Simple v Z) :
    Bounded Mem v (fun w => Vote d (X w) (Y w) (Z w)) :=
  Edge.bounded_vote d b x n

theorem bounded_prior (b : Simple v X) (x : Simple v Y) (n : Simple v Z) :
    Bounded Mem v (fun w => Prior d (X w) (Y w) (Z w)) :=
  Edge.bounded_prior d b x n

theorem bounded_error (b : Simple v X) (x : Simple v Y) (n : Simple v Z) :
    Bounded Mem v (fun w => Error d (X w) (Y w) (Z w)) :=
  Edge.bounded_error d b x (d.inner.simple_encode (Term.param _).simple n)

theorem bounded_index (b : Simple v X) (x : Simple v Y) (n : Simple v Z) :
    Bounded Mem v (fun w => Index d (X w) (Y w) (Z w)) :=
  Edge.bounded_error d b x (d.inner.simple_encode (Term.param _).simple n)

structure Exact (V R E I : Obj β → Obj β → Prop) (b : Obj β) : Prop where
  valid : d.Valid b
  votes : ∀ x n, d.Valid x → Mem (fst x) (fst b) → Cut (kappa β) n →
    (Vote d b x n ↔ V x n)
  harms : ∀ x n, d.Valid x → Mem (fst x) (fst b) → Cut (kappa β) n →
    (Prior d b x n ↔ R x n)
  errors : ∀ j n, Mem j (fst b) → Cut (kappa β) n → (Error d b j n ↔ E j n)
  indices : ∀ t r, Cut (kappa β) t → Cut (kappa β) r → (Index d b t r ↔ I t r)

theorem exact_point (c s : Bool) (j : Obj β) (cj : Cut (theta β) j)
    (v : StrictGraph Mem V) (r : StrictGraph Mem R) (e : StrictGraph Mem E)
    (i : StrictGraph Mem I) :
    ∃ b, Exact d V R E I b ∧ key d b = j ∧ (c = false → Code d b) ∧
      (c = true → Side d s b) := by
  let M (j w : Obj β) :=
    (left d w = boolObj h false ∧ E j (d.index w)) ∨
      (left d w = boolObj h true ∧ I j (d.index w))
  have m : StrictGraph Mem M := by
    let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
    have x := (@Term.coord (Obj β) 2 0).simple
    have w := (@Term.coord (Obj β) 2 1).simple
    have a (k : Bool) := (simple_left d w).eq (Term.param (boolObj h k)).simple
    exact ((SigmaOne.matrix (a false)).strict.conj
      (Blocks.simple_apply e x (d.simple_index w))).disj
      ((SigmaOne.matrix (a true)).strict.conj
        (Blocks.simple_apply i x (d.simple_index w)))
  obtain ⟨b, p, k, q, t⟩ := Edge.exact_point d c s j cj v r m
  refine ⟨b, ⟨p.valid, p.votes, p.harms, ?_, ?_⟩, k, q, t⟩
  · intro u n uY cn
    rw [Error, p.errors _ _ uY (d.inner.small (d.inner.bit false) cn)]
    simp only [M, left_eq d (d.inner.bit false) cn, d.index_eq (d.inner.bit false) cn,
      Short.bit_eq, Bool.false_eq_true, true_and, false_and, or_false]
  · intro u n cu cn
    have uY : Mem u (fst b) := by
      obtain ⟨y, z, rfl, cy, ly, _⟩ := d.of_valid p.valid
      rw [fst_pair]
      exact ((ZFSet.isOrdinal_toZFSet _).mem cy).isTransitive.mem_trans cu ly
    rw [Index, p.errors _ _ uY (d.inner.small (d.inner.bit true) cn)]
    simp only [M, left_eq d (d.inner.bit true) cn, d.index_eq (d.inner.bit true) cn,
      Short.bit_eq, Bool.true_eq_false, true_and, false_and, false_or]

end
end OrdinalRecursion.Splitting.Report.LowEdge
