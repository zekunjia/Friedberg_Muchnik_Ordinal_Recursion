module

public import Friedberg_Muchnik_Ordinal_Recursion.Definability.NormalForm
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.Approximation
public import Friedberg_Muchnik_Ordinal_Recursion.NativeRun.History
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.Exhaustion

@[expose] public section

namespace OrdinalRecursion.Splitting.OmegaRun

open Ordinal Order ZFSet Decision NativeRun

universe u
variable {β : Ordinal.{u}} {A : Obj β → Obj β → Obj β → Prop}
  {D H F x y z : Obj β}

theorem finite_graph (h : IsSuccLimit β) (d : Cut ω D)
    {P : Obj β → Obj β → Prop} (p : ∀ x, Mem x D → ∃ y, P x y) :
    ∃ G, Shape D G ∧ ∀ x, Mem x D → ∃ y, RowAt G x y ∧ P x y := by
  obtain ⟨α, a, rfl⟩ := (cut_iff h (omega0_le_of_isSuccLimit h) _).1 d
  let I := Set.Iio α
  let _ : Finite I := finite_Iio_of_lt_omega0 a
  let u (i : I) := point h ((i.property.trans a).trans_le (omega0_le_of_isSuccLimit h))
  choose f pf using fun i : I => p (u i) ((point_mem h _ _).2 i.property)
  let range (g : I → Obj β) : Obj β :=
    ⟨ZFSet.range (fun i => (g i).val), (S_rudClosed _).finite_subset (empty_mem_S h)
      ((Set.finite_range (fun i => (g i).val)).subset fun _ m => mem_range.1 m)
      (fun _ m => by obtain ⟨i, rfl⟩ := mem_range.1 m; exact (g i).property)⟩
  let G := range (fun i => Eval.pair (u i) (f i))
  have e (i : I) : RowAt G (u i) (f i) := mem_range.2 ⟨i, rfl⟩
  have read (x y) (r : RowAt G x y) : ∃ i : I, x = u i ∧ y = f i := by
    obtain ⟨i, v⟩ := mem_range.1 (show (Eval.pair x y).val ∈ ZFSet.range
      (fun i => (Eval.pair (u i) (f i)).val) from r)
    exact ⟨i, Eval.pair_eq.mp (Subtype.ext v.symm)⟩
  refine ⟨G, ⟨range f, ?_, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨i, v⟩ := mem_range.1 (show y.val ∈ ZFSet.range
      (fun i => (Eval.pair (u i) (f i)).val) from hy)
    exact ⟨u i, (point_mem h _ _).2 i.property, f i, mem_range.2 ⟨i, rfl⟩, Subtype.ext v.symm⟩
  · intro t _ y _ z _ r q
    obtain ⟨i, rfl, rfl⟩ := read t y r
    obtain ⟨j, s, rfl⟩ := read _ z q
    exact congrArg f (Subtype.ext ((point_eq h _ _).1 s))
  · intro t m
    obtain ⟨i, hi, rfl⟩ := (cut_iff h (a.trans_le (omega0_le_of_isSuccLimit h)).le _).1 m
    exact ⟨_, e ⟨i, hi⟩, pf ⟨i, hi⟩⟩

theorem forall_finite (h : IsSuccLimit β) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
    {p : Γ × Obj β → Prop} {d : Γ → Obj β} (n : SigmaTwo Mem (Bind v) p) (t : Term v d) :
    SigmaTwo Mem v (fun w => Cut ω (d w) ∧ ∀ x, Mem x (d w) → p (w, x)) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨q, b, e⟩ := SigmaTwo.packed h n
  have B := Term.last (v := v)
  have G := Term.last (v := Bind v)
  have x := Term.last (v := Bind (Bind v))
  have d0 := Bounded.cut h (omega0_le_of_isSuccLimit h) t
  have all := Bounded.ball t.lift.lift (B.lift.lift.simple.bex
    (Bounded.rowAt G.lift.lift x.lift .last))
  have q' := b.subst (Subst.bind (Subst.bind
    (show Subst v (Bind (Bind v)) (fun w => w.1.1) from fun ht => (Term.var ht).lift.lift)))
  have r := (SigmaOne.matrix (Bounded.rowAt G.lift.lift x.lift .last)).conj q'
  apply ((SigmaOne.matrix d0).strict.conj
    (((SigmaOne.matrix all).strict.conj (.rejection r.ex.ex)).ex.ex)).congr
  intro w
  apply and_congr_right
  intro cw
  constructor
  · rintro ⟨B, G, tot, no⟩ i hi
    obtain ⟨u, _, r⟩ := tot i hi
    exact (e (w, i)).2 ⟨u, fun a => no ⟨i, u, r, a⟩⟩
  · intro tot
    obtain ⟨G, s, k⟩ := finite_graph h cw (P := fun x y => ¬ q ((w, x), y))
      (fun i hi => (e _).1 (tot i hi))
    have ss := s
    obtain ⟨B, v, _⟩ := ss
    refine ⟨B, G, ?_, ?_⟩
    · intro i hi
      obtain ⟨u, r, _⟩ := k i hi
      exact ⟨_, (v.row r).2, r⟩
    · rintro ⟨i, u, r, m⟩
      obtain ⟨y, t, n⟩ := k i (s.domain r)
      exact n (s.unique r t ▸ m)

def History (A : Obj β → Obj β → Obj β → Prop) (D H : Obj β) :=
  Shape D H ∧ Cut ω D ∧ ∀ x, Mem x D → ∃ y, RowAt H x y ∧ A x (cut x H) y

def Value (A : Obj β → Obj β → Obj β → Prop) (x y : Obj β) :=
  ∃ H, History A x H ∧ A x H y

theorem history_strict (h : IsSuccLimit β) (n : Strict3 Mem A) : StrictGraph Mem (History A) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have c := @Term.coord (Obj β) 2
  have x := Term.last (v := coords (α := Obj β) 2)
  have y := Term.last (v := Bind (coords (α := Obj β) 2))
  have a : SigmaTwo Mem (Bind (Bind (coords 2)))
      (fun w => A w.1.2 (cut w.1.2 (w.1.1 1)) w.2) := by
    refine SigmaTwo.subst_simple n (f := fun w : ((Fin 2 → Obj β) × Obj β) × Obj β =>
        ![w.1.2, cut w.1.2 (w.1.1 1), w.2]) ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.cases x.lift.simple (fun k => ?_) i
    refine Fin.cases (simple_cut x.lift.simple (c 1).lift.lift.simple) (fun m => ?_) k
    exact Fin.cases y.simple (fun o => Fin.elim0 o) m
  have step := ((SigmaOne.matrix (Bounded.rowAt (c 1).lift.lift x.lift y)).strict.conj a).ex
  exact (shape_native (c 0) (c 1)).strict.conj (forall_finite h step (c 0))

theorem value_strict (h : IsSuccLimit β) (n : Strict3 Mem A) : StrictGraph Mem (Value A) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have c := @Term.coord (Obj β) 2
  exact (((history_strict h n).apply (c 0).lift .last).conj
    (n.apply (c 0).lift .last (c 1).lift)).ex

theorem History.restrict (v : History A D H) (hx : Mem x D) : History A x (cut x H) := by
  have lt : Cut ω x := (isOrdinal_toZFSet _).isTransitive.mem_trans hx v.2.1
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

theorem histories (h : IsSuccLimit β) : TotalOn ω (History A) := by
  intro D d
  induction D using WellFounded.induction
      (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf) with
  | h D ih =>
    have prev (x) (hx : Mem x D) : ∃ y, Value A x y := by
      obtain ⟨H, v, _⟩ := ih x hx ((isOrdinal_toZFSet _).isTransitive.mem_trans hx d)
      obtain ⟨y, p, _⟩ := t x H v
      exact ⟨y, H, v, p⟩
    obtain ⟨G, s, g⟩ := finite_graph h d prev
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

theorem values (h : IsSuccLimit β) : TotalOn ω (Value A) := by
  intro x m
  obtain ⟨H, v, _⟩ := histories t h x m
  obtain ⟨y, a, _⟩ := t x H v
  have e : Value A x y := ⟨H, v, a⟩
  exact ⟨y, e, fun _ b => b.unique t e⟩

omit t in
theorem recursion (h : IsSuccLimit β) (n : Strict3 Mem A)
    (t : ∀ i H, History A i H → ∃! y, A i H y) :
    StrictGraph Mem (History A) ∧ StrictGraph Mem (Value A) ∧
      TotalOn ω (History A) ∧ TotalOn ω (Value A) :=
  ⟨history_strict h n, value_strict h n, histories t h, values t h⟩

end OrdinalRecursion.Splitting.OmegaRun
