module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelIntervals

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {i j z T L K U A : Obj height.{u}} {S F : Obj height.{u} → Prop}
  {R : Obj height.{u} → Obj height → Prop} {w : Bool}

theorem graph_rows (h : Graph omegaOne alephL i K) : Mem K rows := by
  obtain ⟨a, ha, _, e⟩ := h
  obtain rfl : K = segment ha := Subtype.ext e.symm
  exact segment_cut ha

theorem marked_span (s : Span T i K U) (v : Interval K U z) : Marked T z ↔ Cluster T i := by
  constructor
  · rintro ⟨j, _, c, _, _, _, _, p, q⟩
    exact span_unique p s q v ▸ c
  · intro e
    obtain ⟨_, _, g⟩ := s.2.2.2
    exact ⟨i, s.1, e, _, graph_rows s.2.2.1, _, graph_rows g, s, v⟩

theorem marked_above (t : Everywhere T) (p : ∀ i j, RowAt T i j → Step L S F R i j)
    (w : Bool) (a : Mem A rows) :
    ∃ K U, Mem A K ∧ Mem K rows ∧ Gap L S F R K U ∧ (∃ z, Mem z L ∧ Interval K U z) ∧
      ∀ z, Interval K U z → (Marked T z ↔ w = true) := by
  obtain ⟨b, hb, n⟩ := cut_bound a
  have e : Mem (idx hb) time := (cut_point limit _).2 hb
  obtain ⟨i, d, m, c, y⟩ : ∃ i, Mem i time ∧ Mem (idx hb) i ∧ Closed T i ∧
      (Cluster T i ↔ w = true) := by
    cases w with
    | true =>
      obtain ⟨i, d, m, c, k⟩ := unbounded_cluster t e
      exact ⟨i, d, m, c, iff_of_true k rfl⟩
    | false =>
      obtain ⟨i, d, m, c, k⟩ := unbounded_isolated t e
      exact ⟨i, d, m, c, iff_of_false k (by decide)⟩
  obtain ⟨j, h⟩ := next_exists t d
  obtain ⟨K, U, k, u, g, o⟩ := p _ _ h.2.1
  have s : Span T i K U := ⟨d, c, k, j, h, u⟩
  refine ⟨K, U, ?_, graph_rows k, g, o, fun _ q => (marked_span s q).trans y⟩
  obtain ⟨v, hv, rfl⟩ := (cut_iff limit (one_lt_alpha.trans proper).le _).1 d
  obtain rfl := k.right_unique (idx_graph hv)
  exact segment_incl hb hv ((point_mem limit _ _).1 m).le A n

def Color (T L : Obj height.{u}) (w : Bool) (A : Obj height) :=
  ∀ z, Mem z A ↔ Mem z L ∧ (Marked T z ↔ w = true)

theorem both_colors (T L : Obj height.{u}) :
    ∃ Z : Bool → Obj height, Join Mem L (Z false) (Z true) ∧
      (∀ z, Mem z (Z false) → ¬ Mem z (Z true)) ∧ ∀ w, Color T L w (Z w) := by
  obtain ⟨V, b⟩ := (bounded_marked T (Term.coord 0)).separate (p := Marked T) L
  let Z : Bool → Obj height.{u} := fun w => if w then V else remove L V
  have c (z) : Mem z (Z false) ↔ Mem z L ∧ ¬ Mem z V := mem_remove
  refine ⟨Z, ⟨fun _ m => ((c _).1 m).1, fun _ m => ((b _).1 m).1, ?_⟩,
    fun _ m => ((c _).1 m).2, ?_⟩
  · intro z m
    exact or_iff_not_imp_right.mpr fun n => (c z).2 ⟨m, n⟩
  · rintro (_|_) z
    · rw [c, b]
      simp only [Bool.false_eq_true, iff_false]
      exact and_congr_right fun m => not_congr (and_iff_right m)
    · change Mem z V ↔ _
      simp [b]

theorem Color.cofinal (c : Cofinal L) (t : Everywhere T)
    (p : ∀ i j, RowAt T i j → Step L S F R i j) (e : Color T L w A) : Cofinal A := by
  refine ⟨fun _ a => c.below _ ((e _).1 a).1, ?_, fun _ a => c.card _ ((e _).1 a).1⟩
  intro k m
  obtain ⟨K, U, h, n, _, ⟨z, y, q⟩, g⟩ := marked_above t p w m
  have s := c.below _ y
  have r : Mem k z := by
    rcases Tame.compare (δ := alpha) s n with b|rfl|b
    · exact (q.1 b).elim
    · exact h
    exact ((ZFSet.isOrdinal_toZFSet alpha).mem s).isTransitive.mem_trans h b
  exact ⟨z, (e _).2 ⟨y, g z q⟩, fun _ d =>
    ((ZFSet.isOrdinal_toZFSet alpha).mem s).isTransitive.mem_trans d r⟩

theorem Color.omits (t : Everywhere T) (p : ∀ i j, RowAt T i j → Step L S F R i j)
    (r : Catalog R) (e : Color T L w A) : ¬ Offers (Success S) (Lists A F) := by
  refine gap_obstruction (fun _ m => ((e _).1 m).1) r (fun k h => ?_)
  obtain ⟨K, U, o, _, g, _, y⟩ := marked_above t p (!w) h
  refine ⟨K, U, o, g, fun z a v b => ?_⟩
  have c := (((e _).1 a).2).symm.trans (y z ⟨v, b⟩)
  cases w <;> simp at c

end OrdinalRecursion.Splitting.Friedman.Levels
