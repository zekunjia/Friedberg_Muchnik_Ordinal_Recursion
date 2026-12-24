module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Box
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.AvoidBatch
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Groups

@[expose] public section

namespace OrdinalRecursion.Splitting.Avoid

open Ordinal Order High Eval

universe u

variable {β μ : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {x y r t s u e w H A B O Y N V z l : Γ → Obj β}

theorem correct_native (h : IsSuccLimit β) (i : Bool) (a : Simple v u) (b : Simple v e)
    (c : Simple v H) (d : Simple v B) (g : Simple v N) :
    SigmaOne Mem v (fun w => Correct h i (u w) (e w) (H w) (B w) (N w)) := by
  have k := (Term.last (v := v)).lift
  have l := bounded_span h i a.lift.lift b.lift.lift c.lift.lift k.simple
  have q := g.lift.lift.eq (simple_remove Term.last.simple d.lift.lift)
  exact ((SigmaOne.matrix l).conj ((SigmaOne.stage k .last).conj (.matrix q))).ex.ex

theorem incorrect_native (h : IsSuccLimit β) (hc : Collection β)
    (i : Bool) (a : Simple v u) (b : Simple v e)
    (c : Simple v H) (d : Simple v B) (g : Simple v N) :
    SigmaOne Mem v (fun w => ¬ Correct h i (u w) (e w) (H w) (B w) (N w)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have k := Term.last (v := v)
  have l := bounded_span h i a.lift b.lift c.lift k.simple
  have q := g.lift.lift.eq (simple_remove Term.last.simple d.lift.lift)
  have z := (SigmaOne.matrix (Bounded.cut h le_rfl k).neg).disj
    ((SigmaOne.stage k.lift .last).conj (.matrix q.neg)).ex
  refine ((SigmaOne.matrix l).conj z).ex.congr ?_
  intro w
  constructor
  · rintro ⟨l, t, r⟩ ⟨m, D, s, d, eq⟩
    have u : l = m := obj_ext fun x => (t x).trans (s x).symm
    subst m
    obtain ⟨δ, hd, p, f⟩ := (stage_iff h).mp d
    rcases r with out | ⟨Y, y, bad⟩
    · exact out (Ordinal.mem_toZFSet_iff.mpr ⟨δ, hd, p.symm⟩)
    · obtain ⟨ν, _, t, e⟩ := (stage_iff h).mp y
      obtain rfl := Ordinal.toZFSet_injective (p.symm.trans t)
      have same : Y = D := Subtype.ext (e.trans f.symm)
      subst Y
      exact bad eq
  · intro bad
    obtain ⟨l, f⟩ := span_exists h hc i (u w) (e w) (H w)
    refine ⟨l, f, ?_⟩
    by_cases m : Cut β l
    · obtain ⟨δ, hd, rfl⟩ := (cut_iff h le_rfl _).mp m
      have t := (stage_iff h (i := point h hd) (y := fine h hd)).mpr ⟨δ, hd, rfl, rfl⟩
      exact .inr ⟨_, t, fun eq => bad ⟨_, _, f, t, eq⟩⟩
    · exact .inl m

def Checks (h : IsSuccLimit β) (μ : Ordinal.{u}) (s H B O Y : Obj β)
    (i : Bool) (u T : Obj β) :=
  Mem u s ∧ Cut μ u ∧ Mem T O ∧ ¬ Pending h i u (fst T) H B Y ∧
    ∀ x, Mem x (output T) → ¬ Mem x (batch i Y)

theorem bounded_checks (h : IsSuccLimit β) (le : μ ≤ projectum β)
    (hs : Simple v s) (c : Simple v H) (d : Simple v B) (o : Simple v O) (g : Simple v Y)
    (i : Bool) (a : Simple v u) (b : Simple v t) :
    Bounded Mem v (fun w => Checks h μ (s w) (H w) (B w) (O w) (Y w) i (u w) (t w)) := by
  have f := bounded_pending h i a (simple_fst b) c d g
  exact (a.mem hs).conj ((Long.simple_cut h (le.trans (projectum_le h)) a).conj
    ((b.mem o).conj (f.neg.conj
      ((simple_output b).ball ((simple_batch i g).lift.mem_term .last).neg))))

variable {R : ObjRel3 β} {f : Obj β → Obj β}

def Excluded (h : IsSuccLimit β) (μ : Ordinal.{u}) (R : ObjRel3 β)
    (s H B O Y : Obj β) (i : Bool) (u T : Obj β) :=
  ¬ Checks h μ s H B O Y i u T ∨
    (∃ Q, R u s Q ∧ ¬ Mem (fst T) Q) ∨ ¬ Correct h i u (fst T) H B (input T)

theorem excluded_iff (h : IsSuccLimit β) (g : Grouping.Stable h μ R f)
    {s : Obj β} (hs : Cut β s) {H B O Y : Obj β} {i : Bool} {u T : Obj β} :
    Excluded h μ R s H B O Y i u T ↔ ¬ Eligible h μ R s H B O Y i u T := by
  constructor
  · rintro no ⟨a, b, m, ⟨Q, t, w⟩, p, c, d⟩
    rcases no with q | ⟨W, r, n⟩ | k
    · exact q ⟨a, b, m, p, d⟩
    · exact n ((g.total u b s hs).unique t r ▸ w)
    · exact k c
  · intro n
    by_cases q : Checks h μ s H B O Y i u T
    · obtain ⟨a, b, m, p, d⟩ := q
      obtain ⟨Q, t, _⟩ := g.total u b s hs
      by_cases w : Mem (fst T) Q
      · exact .inr (.inr fun c => n ⟨a, b, m, ⟨Q, t, w⟩, p, c, d⟩)
      · exact .inr (.inl ⟨Q, t, w⟩)
    · exact .inl q

theorem eligible_native (h : IsSuccLimit β) (le : μ ≤ projectum β)
    (g : Grouping.Stable h μ R f)
    (hs : Simple v s) (c : Simple v H) (d : Simple v B) (o : Simple v O) (p : Simple v Y)
    (i : Bool) (a : Simple v u) (b : Simple v t) :
    SigmaOne Mem v (fun w => Eligible h μ R (s w) (H w) (B w) (O w) (Y w) i (u w) (t w)) := by
  have q := g.native.on_simple a.lift hs.lift Term.last.simple
  have m := (simple_fst b.lift).mem Term.last.simple
  have n := bounded_pending h i a (simple_fst b) c d p
  have r := correct_native h i a (simple_fst b) c d (simple_input b)
  have j := (simple_output b).ball ((simple_batch i p).lift.mem_term .last).neg
  exact (SigmaOne.matrix (a.mem hs)).conj
    ((SigmaOne.matrix (Long.simple_cut h (le.trans (projectum_le h)) a)).conj
      ((SigmaOne.matrix (b.mem o)).conj ((q.conj (.matrix m)).ex.conj
        ((SigmaOne.matrix n.neg).conj (r.conj (.matrix j))))))

theorem excluded_native (h : IsSuccLimit β) (hc : Collection β) (le : μ ≤ projectum β)
    (g : Grouping.Stable h μ R f)
    (hs : Simple v s) (c : Simple v H) (d : Simple v B) (o : Simple v O) (p : Simple v Y)
    (i : Bool) (a : Simple v u) (b : Simple v t) :
    SigmaOne Mem v (fun w => Excluded h μ R (s w) (H w) (B w) (O w) (Y w) i (u w) (t w)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have j := bounded_checks h le hs c d o p i a b
  have q := g.native.on_simple a.lift hs.lift Term.last.simple
  have m := (simple_fst b.lift).mem Term.last.simple
  exact (SigmaOne.matrix j.neg).disj ((q.conj (.matrix m.neg)).ex.disj
    (incorrect_native h hc i a (simple_fst b) c d (simple_input b)))

theorem bounded_earlier (j i : Bool) (k : Simple v x) (a : Simple v u) :
    Bounded Mem v (fun w => Earlier j (x w) i (u w)) := by
  by_cases t : j = false ∧ i = true
  · exact ((k.mem a).disj (k.eq a)).congr fun _ => by simp only [Earlier, t, and_true]
  · exact (k.mem a).congr fun _ => by simp only [Earlier, t, and_false, or_false]

end OrdinalRecursion.Splitting.Avoid
