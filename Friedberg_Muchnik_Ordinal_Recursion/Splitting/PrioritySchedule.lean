module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Transfinite
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PriorityStep
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.EventBounds

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Priority

open High Eval Decision Schedule Approximation

variable (h : IsSuccLimit β) {R E : Obj β → Obj β → Prop} {ℓ : Obj β → Obj β}
  {i j k m n s t q r x y z P U H G : Obj β}

structure Run (h : IsSuccLimit β) (W : Obj β) where
  E : Obj β → Obj β → Prop
  R : Obj β → Obj β → Prop
  ℓ : Obj β → Obj β
  H : StrictCofinalityIndex β → Obj β
  w : StrictCofinalityIndex β → Obj β
  B : Windows h
  short : theta β ≤ kappa β
  list : ListCodes E
  lag : Delay h W ℓ
  cert : Transfinite.Certificates (Step h W B E ℓ) R
  valid : ∀ n, R (obj h n) (H n)
  entry : ∀ n, RowAt (H (next h n)) (obj h n) (w n)

theorem run_exists (b : kappa β ≤ sigmaOneCof β) (B : Windows h) (s : theta β ≤ kappa β) (W : Obj β) (e : ListCodes E) (l : Delay h W ℓ) :
    Nonempty (Run h W) := by
  obtain ⟨R, d⟩ := Transfinite.certified_with h (E := Eq) (.inl ⟨b, rfl⟩) (strict_step h W B l e) (total_step h W B e ℓ)
  choose H valid using fun n => (d.total _ (obj_cut h n)).exists
  choose w z using fun n => d.rows _ _ _ (valid (next h n)) ((obj_mem h _ _).mpr (next_gt h n))
  exact ⟨E, R, ℓ, H, w, B, s, e, l, d, valid, z⟩

namespace Run

variable {h : IsSuccLimit β} {W : Obj β} (d : Run h W) {a b c k' : StrictCofinalityIndex β}

noncomputable def row (a : StrictCofinalityIndex β) := pair (obj h a) (d.w a)

@[simp] theorem time (a : StrictCofinalityIndex β) : fst (d.row a) = obj h a := fst_pair _ _
@[simp] theorem record (a : StrictCofinalityIndex β) : data (d.row a) = fst (d.w a) := by rw [data, row, snd_pair]

theorem at_time (a : StrictCofinalityIndex β) (v : d.R (obj h a) H) : H = d.H a := d.cert.unique v (d.valid a)

theorem prefix_eq (m : b ≤ a) : cut (obj h b) (d.H a) = d.H b := by
  rcases m.eq_or_lt with rfl | l
  · obtain ⟨_, v, _⟩ := d.cert.shape _ _ (d.valid b)
    exact v.cut_eq
  · exact d.cert.coherent (d.valid a) (d.valid b) ((obj_mem h _ _).mpr l)

theorem present (m : b < a) : Mem (d.row b) (d.H a) := by
  have z := d.entry b
  rw [← d.prefix_eq ((next_le h b a).mpr m), cut_row] at z
  exact z.2

theorem read (m : Mem z (d.H a)) : ∃ b < a, z = d.row b := by
  obtain ⟨_, v, _⟩ := d.cert.shape _ _ (d.valid a)
  obtain ⟨j, t, w, _, rfl⟩ := v z m
  obtain ⟨b, rfl⟩ := of_cut h ((obj_cut h a).of_mem t)
  have eq := d.cert.consistent (d.valid a) (d.valid (next h b)) (show RowAt _ _ _ from m) (d.entry b)
  exact ⟨b, (obj_mem h _ _).mp t, eq.symm ▸ rfl⟩

theorem step (a : StrictCofinalityIndex β) : Step h W d.B d.E d.ℓ (obj h a) (d.H a) (data (d.row a)) := by
  have m := d.cert.step (d.valid (next h a))
    ((obj_mem h _ _).mpr (next_gt h _)) (d.entry a)
  rw [d.prefix_eq ((next_gt h a).le)] at m
  rw [record]
  exact m

def Fires (k a : StrictCofinalityIndex β) := Active h (d.row a) ∧ key (d.row a) = obj h k

theorem cases_active (y : Active h (d.row a)) :
    Cut (tau β) (key (d.row a)) ∧
    ∃ b, d.B.F (key (d.row a)) (obj h a) b ∧
      ((Marker h (d.row a) (key (d.row a)) ∧ snd (fst (data (d.row a))) = b ∧
        ¬ Current h (d.H a) (key (d.row a)) b) ∨
       (Current h (d.H a) (key (d.row a)) b ∧ ∃ p U w v,
        Permit h d.B b (fst (data (d.row a))) p v ∧
        Ready h W d.ℓ (obj h a) (d.H a) p (fst (data (d.row a))) U w ∧
        data (d.row a) = event p (fst (data (d.row a))) U)) := by
  obtain ⟨_, z, _, g⟩ := d.step a
  obtain ⟨c, b, u, e⟩ := g.resolve_left fun v => y v.2
  rcases e with ⟨m, t⟩|⟨m, v⟩
  · have f : key (d.row a) = fst (fst (fst z)) := by simp only [key, loc, t, reset, fst_pair]
    rw [f]
    exact ⟨c, b, u, .inl ⟨⟨y, by rw [t, reset, snd_pair], f⟩,
      by rw [t, reset, fst_pair, snd_pair], m⟩⟩
  · obtain ⟨p, r, t⟩ := v.resolve_right fun j => y j.2
    have f : fst (data (d.row a)) = fst z := by rw [t, event, fst_pair]
    unfold key loc
    rw [f]
    exact ⟨c, b, u, .inr ⟨m, _, _, _, _, p, r, t⟩⟩

theorem priority (y : Active h (d.row a)) : ∃ k, d.Fires k a := by
  obtain ⟨k, r⟩ := of_cut h (show Cut (kappa β) (key (d.row a)) from
    toZFSet_subset_toZFSet_iff.mpr (Approximation.bound h) (d.cases_active y).1)
  exact ⟨k, y, r⟩

theorem action (y : RealAction h (d.row a)) :
    ∃ p U w, d.B.J (snd (loc (d.row a))) p ∧
      Ready h W d.ℓ (obj h a) (d.H a) p (fst (data (d.row a))) U w ∧
      data (d.row a) = event p (fst (data (d.row a))) U := by
  obtain ⟨_, _, _, v⟩ := d.cases_active y.1
  obtain ⟨_, p, U, w, r, m, t⟩ := v.resolve_left fun q => y.2 q.1.2.1
  exact ⟨p, U, w, (d.B.test _ _).mpr ⟨r, m.2.2⟩, t⟩

noncomputable def request (Y p v U w : Obj β) := pair Y (pair (pair p v) (pair U w))

theorem at_request {Y p v U w : Obj β} (e : d.E (obj h a) (request Y p v U w))
    (c : Cut (tau β) (fst (fst Y))) (f : d.B.F (fst (fst Y)) (obj h a) y) :
    Act h W d.B d.ℓ (obj h a) (d.H a) y Y p v U w (data (d.row a)) := by
  obtain ⟨_, z, t, g⟩ := d.step a
  obtain rfl := d.list.lists.single _ _ _ t e
  simp only [request, fst_pair, snd_pair] at g
  obtain ⟨_, x, r, a'⟩ := g.resolve_left fun u => u.1 c
  exact (d.B.total _ _ c (obj_cut h a)).unique r f ▸ a'

theorem same_version {V : Obj β} (m : a ≤ b) (v : Version h (d.H a) (obj h k') V)
    (none : ¬ ∃ j < k', ∃ u, a ≤ u ∧ u < b ∧ d.Fires j u) :
    Version h (d.H b) (obj h k') V := by
  intro z
  rw [v z]
  constructor
  · rintro ⟨p, f⟩
    obtain ⟨t, n, rfl⟩ := d.read p
    exact ⟨d.present (n.trans_le m), f⟩
  · rintro ⟨p, y, c⟩
    obtain ⟨t, n, rfl⟩ := d.read p
    obtain ⟨j, f⟩ := d.priority y
    have r : t < a := lt_of_not_ge fun q => none ⟨j, (obj_mem h _ _).mp (f.2 ▸ c), t, q, n, f⟩
    exact ⟨d.present r, y, c⟩

def Occurs (h : IsSuccLimit β) (H k n : Obj β) :=
  ∃ z, Mem z H ∧ Active h z ∧ key z = k ∧ fst z = n

theorem events : Events.Record h d.Fires d.R (Occurs h) := by
  refine ⟨d.cert.strict, fun n => ⟨_, d.valid n⟩, ?_, ?_⟩
  · have c := @Term.coord (Obj β) 3
    have z := (Term.last (v := coords (α := Obj β) 3)).simple
    exact (c 0).simple.bex ((bounded_active h z).conj
      (((simple_key z).eq (c 1).lift.simple).conj ((simple_fst z).eq (c 2).lift.simple)))
  · intro n G g j t m
    obtain rfl := d.at_time n g
    constructor
    · rintro ⟨z, v, a, y, r⟩
      obtain ⟨s, _, rfl⟩ := d.read v
      rw [time, obj_eq] at r
      exact r ▸ And.intro a y
    · exact fun v => ⟨_, d.present m, v.1, v.2, d.time t⟩

theorem small (f : d.Fires k' a) : k'.val < tau β :=
  (cut_point h _).mp (show Cut (tau β) (obj h k') from f.2 ▸ (d.cases_active f.1).1)

theorem current_unique (m : Current h (d.H a) k x) (v : Current h (d.H a) k y) : x = y := by
  obtain ⟨t, f, u, r, q⟩ := m
  obtain ⟨s, g, p, e, w⟩ := v
  obtain ⟨i, _, rfl⟩ := d.read f
  obtain ⟨j, _, rfl⟩ := d.read g
  have y := q _ g p
  have z := w _ f u
  rw [time, time, obj_mem] at y z
  obtain rfl := le_antisymm (le_of_not_gt z) (le_of_not_gt y)
  exact r.symm.trans e

theorem current_later (m : Current h (d.H a) k y) (l : a ≤ b)
    (no : ∀ t, a ≤ t → t < b → ¬ Marker h (d.row t) k) :
    Current h (d.H b) k y := by
  obtain ⟨z, v, r, p, t⟩ := m
  obtain ⟨s, w, rfl⟩ := d.read v
  refine ⟨_, d.present (w.trans_le l), r, p, fun x hx q => ?_⟩
  obtain ⟨j, u, rfl⟩ := d.read hx
  exact t _ (d.present (lt_of_not_ge fun e => no j e u q)) q

theorem after_reset (m : Marker h (d.row a) k) (r : snd (fst (data (d.row a))) = y) :
    Current h (d.H (next h a)) k y := by
  refine ⟨_, d.present (next_gt h _), m, r, fun z u _ => ?_⟩
  obtain ⟨t, n, rfl⟩ := d.read u
  rw [time, time, obj_mem]
  exact ((below_next h _ _).mp n).not_gt

theorem sample {Y p v U w : Obj β} (e : d.E (obj h a) (request Y p v U w))
    (c : Cut (tau β) (fst (fst Y))) (f : d.B.F (fst (fst Y)) (obj h a) y) :
    Current h (d.H (next h a)) (fst (fst Y)) y := by
  rcases d.at_request e c f with ⟨_, r⟩|⟨m, u⟩
  · apply d.after_reset
    · refine ⟨?_, ?_, ?_⟩
      · rw [Active, r]; exact pair_not_empty h _ _
      · rw [r, reset, snd_pair]
      · rw [key, loc, r, reset, fst_pair, fst_pair, fst_pair]
    · rw [r, reset, fst_pair, snd_pair]
  · apply d.current_later m (next_gt h a).le
    intro t l z g
    obtain rfl := le_antisymm l ((below_next h _ _).mp z)
    rcases u with ⟨_, _, s⟩|⟨_, s⟩
    · have a := g.2.1
      rw [s, event, snd_pair] at a
      exact pair_not_empty h _ _ a
    · exact g.1 s

theorem marker_changes (m : Marker h (d.row a) k) (f : d.B.F k (obj h a) y) :
    ¬ Current h (d.H a) k y := by
  obtain ⟨c, b, u, r⟩ := d.cases_active m.1
  rw [m.2.2] at c u r
  obtain rfl := (d.B.total _ _ c (obj_cut h a)).unique u f
  rcases r with z|⟨_, _, _, _, _, _, _, z⟩
  · exact z.2.2
  · have t := m.2.1
    rw [z, event, snd_pair] at t
    exact (pair_not_empty h _ _ t).elim

theorem current_stable (c : Cut (tau β) k) (f : ∀ t ≥ b, d.B.F k (obj h t) y) :
    ∃ a, b ≤ a ∧ ∀ t ≥ a, Current h (d.H t) k y := by
  let o := (ops h).empty
  let Y := pair (pair k o) o
  obtain ⟨n, e, w⟩ := d.list.often (request Y o o o o) _ (obj_cut h b)
  obtain ⟨s, rfl⟩ := of_cut h (d.list.lists.domain _ _ e)
  have m := (obj_mem h _ _).mp w
  have q : fst (fst Y) = k := by rw [show Y = _ from (rfl : Y = pair (pair k o) o), fst_pair, fst_pair]
  have g := d.sample e (q.symm ▸ c) (q.symm ▸ f s m.le)
  rw [q] at g
  have v := (m.trans (next_gt h s)).le
  refine ⟨_, v, fun t => ?_⟩
  have wf : WellFounded ((· < ·) : StrictCofinalityIndex β → _ → Prop) := wellFounded_lt
  induction t using wf.induction with
  | h t ih =>
    intro z
    exact d.current_later g z fun j l w y =>
      d.marker_changes y (f j (v.trans l)) (ih j w l)

end Run
end Priority
end OrdinalRecursion.Splitting
