module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelClubs
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelDegrees
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelGaps

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {Γ : Type (u+1)} {v : Scope Γ (Obj height.{u})} {x y : Γ → Obj height.{u}}
  {i j k t u z T L K U : Obj height.{u}} {S F : Obj height.{u} → Prop}
  {R : Obj height.{u} → Obj height → Prop}

def Interval (K U z : Obj height.{u}) := ¬ Mem z K ∧ Mem z U

def Step (L : Obj height.{u}) (S F : Obj height → Prop) (R : Obj height → Obj height → Prop)
    (i j : Obj height) :=
  ∃ K U, Graph omegaOne alephL i K ∧ Graph omegaOne alephL j U ∧ Gap L S F R K U ∧
    ∃ z, Mem z L ∧ Interval K U z

theorem step_expanded (L : Obj height.{u}) (s : Matrix S) (f : Matrix F) (r : Catalog R) :
    Expanded (Step L S F R) := by
  intro Γ Δ φ v x y a d
  have K := Argument.last (φ := φ) (v := v)
  have U := Argument.last (φ := extend φ) (v := Bind v)
  have z := Argument.last (φ := extend (extend φ)) (v := Bind (Bind v))
  have w := ((z.mem (.const L)).conj ((z.mem K.lift.lift).neg.conj (z.mem U.lift))).ex
  have g := (gap_expanded L s f r K.lift U).conj w
  exact ((a.lift.lift.heightGraph K.lift).conj ((d.lift.lift.heightGraph U).conj g)).ex.ex

theorem step_exists (c : Cofinal L) (s : Matrix S) (f : Matrix F) (r : Catalog R)
    (d : ¬ StrictPredicate Mem (Success S)) (m : Mem i time) :
    ∃ j, Mem j time ∧ Step L S F R i j := by
  obtain ⟨a, ha, rfl⟩ := (cut_iff limit (one_lt_alpha.trans proper).le _).1 m
  obtain ⟨b, hb, g⟩ := gap_above c.below s f r d (segment_cut ha)
  obtain ⟨z, l, y⟩ := c.unbounded _ (segment_cut ha)
  have p : ¬ Mem z (segment ha) := fun h => ZFSet.mem_irrefl _ (y _ h)
  obtain ⟨w, hw, h⟩ := cut_bound (c.below _ l)
  have t := max_lt hb hw
  exact ⟨idx t, (cut_point limit _).2 t, _, _, idx_graph ha, idx_graph t,
    g.grow (segment_incl _ t (le_max_left _ _)), z, l, p, segment_incl _ t (le_max_right _ _) _ h⟩

theorem intervals (c : Cofinal L) (s : Matrix S) (f : Matrix F) (r : Catalog R)
    (d : ¬ StrictPredicate Mem (Success S)) :
    ∃ T, Everywhere T ∧ ∀ i j, RowAt T i j → Step L S F R i j := by
  obtain ⟨T, t⟩ := Expanded.record (step_expanded L s f r) time_small time_small
  refine ⟨T, fun i m => ?_, fun i j a => ((t i j).1 a).2.2⟩
  obtain ⟨j, b, u⟩ := step_exists c s f r d m
  exact ⟨j, b, (t i j).2 ⟨m, b, u⟩⟩

def Next (T i j : Obj height.{u}) :=
  Mem j time ∧ RowAt T i j ∧ ∀ h, Mem h j → ¬ RowAt T i h

theorem next_exists (t : Everywhere T) (a : Mem i time) : ∃ j, Next T i j := by
  obtain ⟨j, ⟨b, r⟩, u⟩ := (InvImage.wf (fun j : Obj height => j.val) ZFSet.mem_wf).has_min
    {j | Mem j time ∧ RowAt T i j} (t i a)
  exact ⟨j, b, r, fun h g d => u _ ⟨time_inclusion b h g, d⟩ g⟩

def Span (T i K U : Obj height.{u}) :=
  Mem i time ∧ Closed T i ∧ Graph omegaOne alephL i K ∧ ∃ j, Next T i j ∧ Graph omegaOne alephL j U

theorem span_before (p : Span T i K U) {A B : Obj height.{u}} (q : Span T k A B) (s : Mem i k) :
    Included U A := by
  obtain ⟨_, _, _, j, ⟨m, _, t⟩, u⟩ := p
  obtain ⟨n, v, g, _⟩ := q
  obtain ⟨h, e, r⟩ := v _ s
  obtain ⟨a, ha, rfl⟩ := (cut_iff limit (one_lt_alpha.trans proper).le _).1 m
  obtain ⟨b, hb, rfl⟩ := (cut_iff limit (one_lt_alpha.trans proper).le _).1 n
  obtain rfl := u.right_unique (idx_graph ha)
  obtain rfl := g.right_unique (idx_graph hb)
  refine segment_incl ha hb (le_of_not_gt fun w => ?_)
  exact t h (((ZFSet.isOrdinal_toZFSet omegaOne).mem m).isTransitive.mem_trans e
    ((point_mem limit _ _).2 w)) r

theorem span_unique (p : Span T i K U) {A B : Obj height.{u}} (q : Span T k A B)
    (s : Interval K U z) (v : Interval A B z) : i = k := by
  rcases Tame.compare (δ := omegaOne) p.1 q.1 with a|eq|a
  · exact (v.1 (span_before p q a _ s.2)).elim
  · exact eq
  exact (s.1 (span_before q p a _ v.2)).elim

def Marked (T z : Obj height.{u}) :=
  ∃ i, Mem i time ∧ Cluster T i ∧ ∃ K, Mem K rows ∧ ∃ U, Mem U rows ∧
    Span T i K U ∧ Interval K U z

theorem bounded_marked (T : Obj height.{u}) (a : Term v x) :
    Bounded Mem v (fun w => Marked T (x w)) := by
  have i := Term.last (v := v)
  have k := Term.last (v := Bind v)
  have u := Term.last (v := Bind (Bind v))
  have j := Term.last (v := Bind (Bind (Bind v)))
  have h := enumeration limit.{u} proper
  have d := (Bounded.rowAt (.param T) i.lift.lift.lift j).conj
    (.ball j (Bounded.rowAt (.param T) i.lift.lift.lift.lift .last).neg)
  have e := (Term.param time).simple.bex (d.conj (h.bounded j u.lift))
  have c := (Bounded.mem i.lift.lift (.param time)).conj ((bounded_closed T i.lift.lift).conj
    ((h.bounded i.lift.lift k.lift).conj e))
  have q := (Bounded.mem (R := Mem) a.lift.lift.lift k.lift).neg.conj (.mem a.lift.lift.lift u)
  have y := (Term.param rows).simple.bex ((Term.param rows).simple.bex (c.conj q))
  refine ((Term.param time).simple.bex ((bounded_cluster T i).conj y)).congr ?_
  intro w
  unfold Marked Span Next Interval
  simp only [and_assoc]

end OrdinalRecursion.Splitting.Friedman.Levels
