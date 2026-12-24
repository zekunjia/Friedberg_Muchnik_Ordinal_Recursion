module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TransfiniteGraphs

@[expose] public section

namespace OrdinalRecursion.Splitting.Transfinite

open Ordinal Order ZFSet Decision NativeRun High OmegaRun

universe u
variable {β : Ordinal.{u}} {A : ObjRel3 β} {D H F x y z : Obj β}

def History (A : Obj β → Obj β → Obj β → Prop) (D H : Obj β) :=
  Shape D H ∧ Cut (kappa β) D ∧ ∀ x, Mem x D → ∃ y, RowAt H x y ∧ A x (cut x H) y

def Value (A : Obj β → Obj β → Obj β → Prop) (x y : Obj β) :=
  ∃ H, History A x H ∧ A x H y

theorem history_iff :
    History A D H ↔ Cut (kappa β) D ∧ Table D H (bound H) ∧
      ¬ ∃ i w, RowAt H i w ∧ ¬ A i (cut i H) w := by
  constructor
  · intro k
    refine ⟨k.2.1, ⟨?_, ?_, fun _ _ _ _ _ _ => k.1.unique⟩, ?_⟩
    · obtain ⟨_, b, _⟩ := k.1
      intro z hz
      obtain ⟨x, hx, y, _, rfl⟩ := b z hz
      exact ⟨x, hx, y, bound_contains hz, rfl⟩
    · intro i m
      obtain ⟨y, r, _⟩ := k.2.2 i m
      exact ⟨y, bound_contains r, r⟩
    · rintro ⟨i, w, r, no⟩
      obtain ⟨y, t, p⟩ := k.2.2 i (k.1.domain r)
      exact no (k.1.unique t r ▸ p)
  · rintro ⟨d, ⟨b, t, u⟩, k⟩
    refine ⟨⟨_, b, u⟩, d, fun i m => ?_⟩
    obtain ⟨y, _, r⟩ := t i m
    exact ⟨_, r, Classical.byContradiction fun no => k ⟨i, y, r, no⟩⟩

theorem history_rejection (h : IsSuccLimit β) (n : Native3 Mem (fun i H y => ¬ A i H y)) :
    Native2 Mem (fun i H => ¬ History A i H) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have c := @Term.coord (Obj β) 2
  have x := Term.last (v := coords (α := Obj β) 2)
  have y := Term.last (v := Bind (coords (α := Obj β) 2))
  have a : SigmaOne Mem (Bind (Bind (coords 2)))
      (fun w => ¬ A w.1.2 (cut w.1.2 (w.1.1 1)) w.2) := by
    refine SigmaOne.subst_simple n (f := fun w : ((Fin 2 → Obj β) × Obj β) × Obj β =>
        ![w.1.2, cut w.1.2 (w.1.1 1), w.2]) ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.cases x.lift.simple (fun k => ?_) i
    refine Fin.cases (simple_cut x.lift.simple (c 1).lift.lift.simple) (fun m => ?_) k
    exact Fin.cases y.simple (fun o => Fin.elim0 o) m
  have u := ((SigmaOne.matrix (Bounded.rowAt (c 1).lift.lift x.lift y)).conj a).ex.ex
  have d := Bounded.cut h ((kappa_spec h).1.trans (projectum_le h)) (c 0)
  have b := x.simple.eq (unary boundCode (c 1).lift.simple)
  have k := b.conj (table_bounded (c 0).lift (c 1).lift x).neg
  apply ((SigmaOne.matrix d.neg).disj (((SigmaOne.matrix k).ex).disj u)).congr
  intro w
  simp only [history_iff, not_and_or, not_not, exists_eq_left, bound]

theorem history_strict (h : IsSuccLimit β) (n : Native3 Mem (fun i H y => ¬ A i H y)) :
    StrictGraph Mem (History A) :=
  (SigmaTwo.rejection (history_rejection h n)).congr fun _ => not_not

theorem value_strict (h : IsSuccLimit β) (n : Native3 Mem (fun i H y => ¬ A i H y)) :
    StrictGraph Mem (Value A) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have c := @Term.coord (Obj β) 2
  have a : Strict3 Mem A := (SigmaTwo.rejection n).congr fun _ => not_not
  exact (((history_strict h n).apply (c 0).lift .last).conj
    (a.apply (c 0).lift .last (c 1).lift)).ex

theorem History.restrict (v : History A D H) (hx : Mem x D) : History A x (cut x H) := by
  have lt : Cut (kappa β) x := (isOrdinal_toZFSet _).isTransitive.mem_trans hx v.2.1
  have ord := (isOrdinal_toZFSet _).mem v.2.1
  have tr := (isOrdinal_toZFSet _).mem lt
  obtain ⟨B, c, _⟩ := v.1
  refine ⟨⟨B, c.cut x, ?_⟩, lt, ?_⟩
  · intro i _ y _ t _ e f
    exact v.1.unique (cut_row.mp e).2 (cut_row.mp f).2
  · intro i hi
    obtain ⟨y, r, e⟩ := v.2.2 i (ord.isTransitive.mem_trans hi hx)
    have eq : cut i (cut x H) = cut i H :=
      Decision.cut_eq fun _ hj _ => cut_row.trans (and_iff_right (tr.isTransitive.mem_trans hj hi))
    exact ⟨y, cut_row.mpr ⟨hi, r⟩, by rwa [eq]⟩

theorem History.at (v : History A D H) (r : RowAt H x y) : Value A x y := by
  have hx := v.1.domain r
  obtain ⟨t, e, a⟩ := v.2.2 x hx
  exact ⟨_, v.restrict hx, v.1.unique e r ▸ a⟩

variable (t : ∀ i H, History A i H → ∃! y, A i H y)
include t

theorem History.unique (v : History A D H) (w : History A D F) : H = F := by
  induction D using WellFounded.induction
      (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf) generalizing H F with
  | h D ih =>
    apply v.1.ext w.1
    intro x y
    by_cases hx : Mem x D
    · have eq := ih x hx (v.restrict hx) (w.restrict hx)
      obtain ⟨a, ra, ea⟩ := v.2.2 x hx
      obtain ⟨b, rb, eb⟩ := w.2.2 x hx
      rw [← eq] at eb
      have ab := (t x _ (v.restrict hx)).unique ea eb
      subst b
      exact ⟨fun r => v.1.unique ra r ▸ rb, fun r => w.1.unique rb r ▸ ra⟩
    · exact iff_of_false (fun r => hx (v.1.domain r)) (fun r => hx (w.1.domain r))

theorem Value.unique (v : Value A x y) (w : Value A x z) : y = z := by
  obtain ⟨H, a, e⟩ := v
  obtain ⟨F, b, g⟩ := w
  obtain rfl := a.unique t b
  exact (t x H a).unique e g

variable (n : Native3 Mem (fun i H y => ¬ A i H y))
  (b : kappa β ≤ sigmaOneCof β ∨ ∀ i H y, History A i H → A i H y → Cut (projectum β) y)
include n b

theorem histories (h : IsSuccLimit β) : TotalOn (kappa β) (History A) := by
  intro D d
  induction D using WellFounded.induction
      (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf) with
  | h D ih =>
    have prev (x) (hx : Mem x D) : ∃! y, Value A x y := by
      obtain ⟨H, v, _⟩ := ih x hx ((isOrdinal_toZFSet _).isTransitive.mem_trans hx d)
      obtain ⟨y, p, _⟩ := t x H v
      have e : Value A x y := ⟨H, v, p⟩
      exact ⟨y, e, fun _ q => q.unique t e⟩
    obtain ⟨G, s, g⟩ := short_graph h d (value_strict h n) prev (b.imp
      (fun l => toZFSet_subset_toZFSet_iff.2 l d) (by
        rintro u i y _ ⟨H, a, p⟩
        exact u i H y a p))
    have v : History A D G := by
      refine ⟨s, d, fun x m => ?_⟩
      obtain ⟨y, r, H, v, a⟩ := g x m
      have e : cut x G = H := by
        obtain ⟨B, r, _⟩ := v.1
        rw [← r.cut_eq]
        apply Decision.cut_eq
        intro i mi z
        obtain ⟨j, q, u⟩ := g i (((isOrdinal_toZFSet _).mem d).isTransitive.mem_trans mi m)
        obtain ⟨k, w, _⟩ := v.2.2 i mi
        obtain rfl := u.unique t (v.at w)
        exact ⟨fun p => s.unique q p ▸ w, fun p => v.1.unique w p ▸ q⟩
      exact ⟨y, r, e ▸ a⟩
    exact ⟨G, v, fun _ b => b.unique t v⟩

theorem values (h : IsSuccLimit β) : TotalOn (kappa β) (Value A) := by
  intro x m
  obtain ⟨H, v, _⟩ := histories t n b h x m
  obtain ⟨y, a, _⟩ := t x H v
  have e : Value A x y := ⟨H, v, a⟩
  exact ⟨y, e, fun _ b => b.unique t e⟩

end OrdinalRecursion.Splitting.Transfinite
