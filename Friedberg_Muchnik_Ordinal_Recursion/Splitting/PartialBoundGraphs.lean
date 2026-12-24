module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Transfinite

@[expose] public section

namespace OrdinalRecursion.Splitting.Transfinite

open Ordinal Order Eval NativeRun High OmegaRun

universe u
variable {β : Ordinal.{u}} {P E R : Obj β → Obj β → Prop} {D G H : Obj β}

def Prefix (P : Obj β → Obj β → Prop) (D G : Obj β) :=
  Cut (kappa β) D ∧ ExactGraph P D G

theorem prefix_total (h : IsSuccLimit β) (n : StrictGraph Mem P) (t : TotalOn (kappa β) P)
    (c : kappa β ≤ sigmaOneCof β ∨ ∀ i y, Cut (kappa β) i → P i y → Cut (projectum β) y) :
    TotalOn (kappa β) (Prefix P) := by
  intro D d
  obtain ⟨δ, a, e⟩ := mem_toZFSet_iff.1 d
  have m (x : Obj β) (b : Cut δ x) : Cut (kappa β) x := toZFSet_subset_toZFSet_iff.2 a.le b
  obtain ⟨G, g, u⟩ := short_exact h a n (fun x b => t x (m x b)) e.symm
    (c.imp (fun q => a.trans_le q) fun q x y b => q x y (m x b))
  exact ⟨G, ⟨d, g⟩, fun _ r => u _ r.2⟩

def Mismatch (E : Obj β → Obj β → Prop) (H G : Obj β) :=
  ∃ i k w y, RowAt H i k ∧ E k w ∧ RowAt G i y ∧ fst w ≠ y

theorem mismatch_native (e : Native2 Mem E) : Native2 Mem (Mismatch E) := by
  have t := @Term.coord (Obj β) 2
  have i := (Term.last (v := coords (α := Obj β) 2)).lift.lift.lift
  have k := (Term.last (v := Bind (coords (α := Obj β) 2))).lift.lift
  have w := (Term.last (v := Bind (Bind (coords (α := Obj β) 2)))).lift
  have y := Term.last (v := Bind (Bind (Bind (coords (α := Obj β) 2))))
  have a := Bounded.rowAt (t 0).lift.lift.lift.lift i k
  have b := Bounded.rowAt (t 1).lift.lift.lift.lift i y
  have d := ((simple_fst w.simple).eq y.simple).neg
  exact ((SigmaOne.matrix a).conj ((e.apply k w).conj (.matrix (b.conj d)))).ex.ex.ex.ex

theorem prefix_iff (t : TotalOn (kappa β) P)
    (v : Certificates (fun i _ y => P i y) R E) (r : R D H) :
    Prefix P D G ↔ (∃ B, Table D G B) ∧ ¬ Mismatch E H G := by
  have f (i) (m : Mem i D) := t i (Tame.earlier m (v.domain _ _ r))
  constructor
  · rintro ⟨_, g⟩
    refine ⟨⟨bound G, ?_, ?_, ?_⟩, ?_⟩
    · intro z hz
      obtain ⟨x, m, y, p, rfl⟩ := (g z).1 hz
      exact ⟨x, m, y, bound_contains hz, rfl⟩
    · intro i m
      obtain ⟨y, p, _⟩ := f i m
      have b := (Scale.exact_row g).2 ⟨m, p⟩
      exact ⟨y, bound_contains b, b⟩
    · intro i m x _ y _ a b
      exact (f i m).unique ((Scale.exact_row g).1 a).2 ((Scale.exact_row g).1 b).2
    · rintro ⟨i, k, w, y, q, e, g', no⟩
      obtain ⟨m, p⟩ := (Scale.exact_row g).1 g'
      exact no ((f i m).unique (v.decoded r m q e) p)
  · rintro ⟨⟨B, b, p, _⟩, no⟩
    have read (i) (m : Mem i D) (y) (q : RowAt G i y) : P i y := by
      obtain ⟨k, a⟩ := v.rows _ _ i r m
      obtain ⟨w, e, u⟩ := v.read _ _ _ _ r m a
      have eq : fst w = y := Classical.byContradiction fun ne => no ⟨i, k, w, y, a, e, q, ne⟩
      exact eq ▸ u
    refine ⟨v.domain _ _ r, fun z => ?_⟩
    constructor
    · intro hz
      obtain ⟨i, m, y, _, rfl⟩ := b z hz
      exact ⟨i, m, y, read i m y hz, rfl⟩
    · rintro ⟨i, m, y, g, rfl⟩
      obtain ⟨x, _, q⟩ := p i m
      exact (f i m).unique (read i m x q) g ▸ q

theorem prefix_strict (h : IsSuccLimit β) (n : StrictGraph Mem P) (t : TotalOn (kappa β) P) :
    StrictGraph Mem (Prefix P) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨E, R, v⟩ := certified_run h (A := fun i _ y => P i y)
    (n.apply (.coord 0) (.coord 2)) (fun i _ d => (t i d).exists)
  have c := @Term.coord (Obj β) 2
  have a : StrictGraph Mem (fun i G => ∃ B, Table i G B) := (SigmaOne.matrix (table_bounded (c 0).lift (c 1).lift .last)).ex.strict
  have b := SigmaTwo.rejection ((mismatch_native v.storage.native).apply .last (c 1).lift)
  refine ((v.strict.apply (c 0).lift .last).conj
    ((a.apply (c 0).lift (c 1).lift).conj b)).ex.congr ?_
  intro w
  constructor
  · rintro ⟨H, r, g⟩
    exact (prefix_iff t v r).2 g
  · intro p
    obtain ⟨H, r, _⟩ := v.total _ p.1
    exact ⟨H, r, (prefix_iff t v r).1 p⟩

end OrdinalRecursion.Splitting.Transfinite
