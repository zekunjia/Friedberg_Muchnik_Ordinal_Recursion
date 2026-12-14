module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.ExecutionSpec
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.FinalRead
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.Layout

namespace OrdinalRecursion.Long.Run

@[expose] public section

open Order Ordinal Schedule High

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d}
  {E A : Obj β → Obj β → Prop} {T : Ordinal.{u} → Ordinal.{u}}
  {L : ObjRel4 β} {O : ObjRel4 β} {P : ObjRel4 β}
  {z : Obj β} {M : ObjRel3 β} {J : ObjRel3 β}
  {raw G : StrictCofinalityIndex β → Obj β} {mat : Obj β → Obj β → Obj β → Obj β → Obj β → Prop}
  {i : Bool} {m n : StrictCofinalityIndex β} {x : Obj β} {c : Offer β ρ}

noncomputable def stepFields (X : Obj β) : Obj β :=
  Eval.pair (snd (fst (fst X))) (fst (snd (fst X)))

theorem Execution.fields (a : R.Execution E T L O P z A M J mat raw) (n : StrictCofinalityIndex β) :
    stepFields (raw n) = Eval.pair (R.step n).pack (obj h (R.index n)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, e, _⟩ := a.stage n
  rw [e]
  simp only [stepFields, Batch.record, Eval.quintuple, prepare, fst_pair, snd_pair]

theorem Execution.strict_steps (a : R.Execution E T L O P z A M J mat raw) (e : Presentation E) :
    StrictGraph Mem R.StepGraph := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have w := @Term.coord (Obj β) 2
  have x := (Term.last (v := coords (α := Obj β) 2)).simple
  have p := (RecordRule.strict h e (projectumObj h l) a.solution.rule).apply (w 0).lift .last
  have b := (w 1).lift.simple.eq (Eval.simple_pair (simple_snd (simple_fst (simple_fst x)))
    (simple_fst (simple_snd (simple_fst x))))
  refine (p.conj (SigmaOne.strict (.matrix b))).ex.congr ?_
  intro v
  change (∃ X, RecordRule.Record (projectumObj h l) E M (v 0) X ∧ v 1 = stepFields X) ↔ _
  constructor
  · rintro ⟨X, r, q⟩
    obtain ⟨j, s, rfl⟩ := (a.record _ _).mp r
    exact ⟨j, s, q.trans (a.fields j)⟩
  · rintro ⟨j, s, q⟩
    exact ⟨_, (a.record _ _).mpr ⟨j, s, rfl⟩, q.trans (a.fields j).symm⟩

namespace Layout

theorem small (w : R.Layout G) (n : StrictCofinalityIndex β) :
    Cut (projectum β) (R.step n).bound := by
  rw [w.bound]
  exact d.span_small l t.long n

theorem into_span (w : R.Layout G) (le : m ≤ n) (p : Mem x (R.step m).bound) :
    Mem x (d.span l n) := by
  rw [w.bound] at p
  exact d.span_mono l le p

theorem into_bound (w : R.Layout G) (le : m ≤ n) (p : Mem x (R.step m).bound) :
    Mem x (R.step n).bound := by
  rw [w.bound]
  exact w.into_span le p

theorem level_eq (w : R.Layout G) (s : Slots h l i m n) :
    (R.step n).level = obj h (R.index m) := by
  rw [w.level, prev_eq h s.next_eq, w.history n m s.lt]
  exact keep_eq h l (Labels.tick_small h _)

theorem opens_iff (w : R.Layout G) (n : StrictCofinalityIndex β) (y : Block β) :
    Mem (blockObj h y) (R.step n).opens ↔
    Mem (blockObj h y) (R.step n).bound ∧ ∀ m, m < n → ¬R.Closed y m := by
  rw [w.opens, mem_opens, w.bound]
  refine and_congr_right fun a => ⟨?_, ?_⟩
  · intro no m lt q
    have g := no _ ((obj_mem h _ _).mpr lt)
    rw [w.history n m lt, Profile.closed_iff] at g
    exact g ⟨a, q⟩
  · intro no x m q
    obtain ⟨k, lt, rfl⟩ := (Schedule.within h).mp m
    rw [w.history n k lt, Profile.closed_iff] at q
    exact no k lt q.2

theorem chosen_mem (w : R.Layout G) {y : Block β} {b : Set.Iio ρ} {q : Block β}
    (a : R.Chosen y b n q) : Mem (blockObj h q) (R.step n).bound :=
  ((t.chosen_iff (w.small n)).mp a).2.2.2.2.1

theorem bits_iff (w : R.Layout G) (n m : StrictCofinalityIndex β) (y : Block β) (b : Set.Iio ρ) :
    Mem (Eval.triple (obj h m) (blockObj h y) (t.labelObj b)) (R.step n).oldBits ↔
    m < n ∧ Mem (blockObj h y) (R.step n).bound ∧ Mem (t.labelObj b) (R.step n).bound ∧
    ∃ q, R.Chosen y b m q := by
  rw [w.oldBits, mem_oldBits, w.bound, obj_mem]
  refine and_congr_right fun p => and_congr_right fun hy => and_congr_right fun hb => ?_
  rw [w.history n m p]
  constructor
  · rintro ⟨q, mq, v⟩
    obtain ⟨a, rfl⟩ := of_block_cut h (d.span_below l t.long mq)
    exact ⟨a, ((Profile.chosen_iff t _ _).mp v).2.2.2⟩
  · rintro ⟨q, v⟩
    have mq := w.into_span p.le (w.chosen_mem v)
    exact ⟨_, mq, (Profile.chosen_iff t _ _).mpr ⟨hy, hb, mq, v⟩⟩

theorem metadata (w : R.Layout G) (a : R.Execution E T L O P z A M J mat raw)
    (e : Presentation E)
    (ev : ∀ i X U V, codedTable h i X (ops h).empty U V ↔ ∃ r, mat i X U V r) :
    R.Metadata where
  strict := a.strict_steps e
  evaluator := by rw [a.matrix]; exact ev
  bound := w.small
  below n _ p := d.span_below l t.long (w.into_span (le_refl n) p)
  clock n x p := by rw [w.bound]; exact d.span_tick l n p
  shown n x p := by rw [w.bound]; exact d.span_cut l n p
  time := w.time
  table := w.display
  src := w.src
  dst := w.dst
  level _ _ _ := w.level_eq
  big n := by rw [w.bound]; exact w.big n
  opens := w.opens_iff
  bits := w.bits_iff

theorem prior_column (w : R.Layout G) (a : R.Execution E T L O P z A M J mat raw)
    (lt : m < n) : (prior h l (G n) (obj h m)).column = R.column m := by
  rw [w.history n m lt, a.column m]
  change t.col (R.step m) (R.step m).time = _
  rw [w.time]

theorem old_column (w : R.Layout G) (a : R.Execution E T L O P z A M J mat raw)
    (lt : m < n) : t.col (R.step n) (obj h m) = R.column m := by
  have p := w.prior_column a lt
  have b : Cut (projectum β) (prior h l (G n) (obj h m)).column := by
    rw [p, a.column]
    exact t.col_cut _ _
  exact (t.col_before (w.columns n) (obj_cut h m) ((obj_mem h _ _).mpr lt) b).trans p

theorem recorded_candidate (w : R.Layout G) (a : R.Metadata) (u : R.Dynamics)
    (p : R.Candidate c) (lt : c.start < n) :
    (R.step n).Archived (boolObj h (!t.source c.block c.label)) (blockObj h c.q) := by
  have mq := w.into_span (le_refl n) (p.present a lt.le)
  have mb := w.into_span (le_refl n) (p.label_mem a lt.le)
  have my := w.into_span (le_refl n) (a.block_mem (t.block_ok p.valid) n)
  rw [Input.Archived, w.archive, mem_archive]
  refine ⟨Short.bit_mem _ _, mq, _, (obj_mem h _ _).mpr lt, ?_, _, my, _, mb, ?_⟩
  · rw [w.history n _ lt]
    change keep h l (R.step c.start).dst = _
    rw [p.start_dst a]
    exact keep_eq h l (bit_cut h (omega0_le_of_isSuccLimit (projectum_limit h)) _)
  · rw [w.history n _ lt, Profile.candidate_iff]
    exact ⟨my, mb, mq, p.record u⟩

theorem recorded_commit (w : R.Layout G) (a : R.Metadata) (p : R.Commit c) (lt : c.stop < n) :
    (R.step n).Held (boolObj h (!t.source c.block c.label)) (blockObj h c.q) := by
  have mq := w.into_span lt.le (w.chosen_mem p.2)
  have mb := w.into_span (le_refl n) (p.1.label_mem a (p.1.slot.lt.trans lt).le)
  have my := w.into_span (le_refl n) (a.block_mem (t.block_ok p.1.valid) n)
  rw [Input.Held, w.rest, mem_rest]
  refine ⟨Short.bit_mem _ _, mq, _, (obj_mem h _ _).mpr lt, ?_, _, my, _, mb, ?_⟩
  · rw [w.history n _ lt]
    change keep h l (R.step c.stop).dst = _
    rw [p.1.stop_dst a]
    exact keep_eq h l (bit_cut h (omega0_le_of_isSuccLimit (projectum_limit h)) _)
  · rw [w.history n _ lt, Profile.chosen_iff]
    exact ⟨my, mb, mq, p.2⟩

theorem connections (w : R.Layout G) (a : R.Execution E T L O P z A M J mat raw)
    (m : R.Metadata) (u : R.Dynamics) : R.Connections where
  width n := by rw [w.bound]; exact d.span_width l t.long n
  held _ p _ := w.recorded_commit m p
  archived _ p _ := w.recorded_candidate m u p
  column _ p := w.old_column a (lt_of_le_of_lt p.1.1.2.2.2.1 p.1.slot.lt)

end Layout
end
end OrdinalRecursion.Long.Run
