module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.EdgeCodes

namespace OrdinalRecursion.Splitting.Report.Edge

@[expose] public section

open Ordinal Order Pairing High Outer

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β}
  (d : Blocks h (kappa β)) {x y z b m j n r : Obj β} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {X Y Z : Γ → Obj β}

variable {V R E : Obj β → Obj β → Prop}

def Bundle (V E : Obj β → Obj β → Prop) (x w : Obj β) :=
  (left d w = boolObj h false ∧ V x (d.index w)) ∨
    (left d w = boolObj h true ∧ E (fst x) (d.index w))

theorem bundle_strict (p : StrictGraph Mem V) (q : StrictGraph Mem E) :
    StrictGraph Mem (Bundle d V E) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have x := (@Term.coord (Obj β) 2 0).simple
  have w := (@Term.coord (Obj β) 2 1).simple
  have c (i : Bool) := (simple_left d w).eq (Term.param (boolObj h i)).simple
  exact ((SigmaOne.matrix (c false)).strict.conj
    (Blocks.simple_apply p x (d.simple_index w))).disj
    ((SigmaOne.matrix (c true)).strict.conj
      (Blocks.simple_apply q (simple_fst x) (d.simple_index w)))

def Vote (b a n : Obj β) :=
  Mem (fst a) (fst b) ∧ d.Says false (fst b) (payload d b) a
    (d.inner.encode (boolObj h false) n)

def Error (b j n : Obj β) :=
  d.Says false (fst b) (payload d b) (Eval.pair j (boolObj h false))
    (d.inner.encode (boolObj h true) n)

def Prior (b a n : Obj β) := d.Says true (fst b) (payload d b) a n

theorem bounded_vote (b : Simple v X) (x : Simple v Y) (n : Simple v Z) :
    Bounded Mem v (fun w => Vote d (X w) (Y w) (Z w)) :=
  ((simple_fst x).mem (simple_fst b)).conj
    (d.says_bounded false (simple_fst b) (simple_payload d b) x
      (d.inner.simple_encode (Term.param _).simple n))

theorem bounded_error (b : Simple v X) (x : Simple v Y) (n : Simple v Z) :
    Bounded Mem v (fun w => Error d (X w) (Y w) (Z w)) :=
  d.says_bounded false (simple_fst b) (simple_payload d b)
    (Eval.simple_pair x (Term.param _).simple) (d.inner.simple_encode (Term.param _).simple n)

theorem bounded_prior (b : Simple v X) (x : Simple v Y) (n : Simple v Z) :
    Bounded Mem v (fun w => Prior d (X w) (Y w) (Z w)) :=
  d.says_bounded true (simple_fst b) (simple_payload d b) x n

structure Exact (V R E : Obj β → Obj β → Prop) (b : Obj β) : Prop where
  valid : d.Valid b
  votes : ∀ x n, d.Valid x → Mem (fst x) (fst b) → Cut (kappa β) n →
    (Vote d b x n ↔ V x n)
  harms : ∀ x n, d.Valid x → Mem (fst x) (fst b) → Cut (kappa β) n →
    (Prior d b x n ↔ R x n)
  errors : ∀ j n, Mem j (fst b) → Cut (kappa β) n → (Error d b j n ↔ E j n)

theorem exact_point (c s : Bool) (j : Obj β) (cj : Cut (theta β) j)
    (v : StrictGraph Mem V) (r : StrictGraph Mem R) (e : StrictGraph Mem E) :
    ∃ b, Exact d V R E b ∧ key d b = j ∧ (c = false → Code d b) ∧
      (c = true → Side d s b) := by
  let A := fun i : Bool => if i then R else Bundle d V E
  have p : ∀ i, StrictGraph Mem (A i) := by
    rintro (_|_)
    · exact bundle_strict d v e
    · exact r
  obtain ⟨y, m, Z, q, cy, ly, jy, cm, list, cq, inj, prev⟩ := d.choose_box cj p
  let k := d.inner.encode q m
  let u := d.inner.encode (boolObj h s) k
  let z := d.inner.encode (boolObj h c) u
  let b := Eval.pair y z
  have ck := d.inner.small cq cm
  have cu := d.inner.small (d.inner.bit s) ck
  have cz := d.inner.small (d.inner.bit c) cu
  have fy : fst b = y := fst_pair _ _
  have fz : snd b = z := snd_pair _ _
  have ix : d.index (snd b) = u := by rw [fz]; exact d.index_eq (d.inner.bit c) cu
  have pl : payload d b = k := by rw [payload, ix]; exact d.index_eq (d.inner.bit s) ck
  have kb : key d b = j := by rw [key, fy, pl]; exact d.argument_eq cq cm inj
  have tg : left d (snd b) = boolObj h c := by rw [fz]; exact left_eq d (d.inner.bit c) cu
  have read (x n : Obj β) (mx : Mem x d.box) (xy : Mem (fst x) (fst b)) (cn : Cut (kappa β) n)
      (i : Bool) : d.Says i (fst b) (payload d b) x n ↔ A i x n := by
    rw [fy, pl, d.says_iff cq cm list]
    exact prev x n mx (fy ▸ xy) cn i
  refine ⟨b, ⟨d.valid_pair.mpr ⟨cy, ly, cz⟩, ?_, ?_, ?_⟩, kb, ?_, ?_⟩
  · intro x n vx xy cn
    rw [Vote, and_iff_right xy, read _ _ vx.1 xy (d.inner.small (d.inner.bit false) cn)]
    change Bundle d V E x _ ↔ _
    simp only [Bundle, left_eq d (d.inner.bit false) cn, d.index_eq (d.inner.bit false) cn,
      Short.bit_eq, Bool.false_eq_true, true_and, false_and, or_false]
  · exact fun _ _ vx xy cn => read _ _ vx.1 xy cn true
  · intro l n m cn
    have cx : Mem (Eval.pair l (boolObj h false)) d.box :=
      productObj_iff.mpr ⟨_, _, rfl, Tame.earlier (fy ▸ m) cy, d.inner.bit false⟩
    rw [Error, read _ _ cx (by rwa [fst_pair]) (d.inner.small (d.inner.bit true) cn)]
    change Bundle d V E (Eval.pair l _) _ ↔ _
    simp only [Bundle, left_eq d (d.inner.bit true) cn, d.index_eq (d.inner.bit true) cn,
      fst_pair, Short.bit_eq, Bool.true_eq_false, true_and, false_and, false_or]
  · intro a
    exact ⟨a ▸ tg, by rwa [kb, fy]⟩
  · intro a
    exact ⟨a ▸ tg, by rw [ix]; exact left_eq d (d.inner.bit s) ck⟩

end
end OrdinalRecursion.Splitting.Report.Edge
