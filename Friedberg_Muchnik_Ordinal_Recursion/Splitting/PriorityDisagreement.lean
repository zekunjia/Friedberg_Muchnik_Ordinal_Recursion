module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PriorityPositiveTest
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FiniteInjury
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Joint

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Priority

open High Eval Decision Schedule Approximation

variable (h : IsSuccLimit β) {R E : Obj β → Obj β → Prop} {ℓ : Obj β → Obj β}
  {i j k m n s t q r x y z P U H G : Obj β}

namespace Run

variable {h : IsSuccLimit β} {W : Obj β} (d : Run h W) {a b c l u : StrictCofinalityIndex β}

theorem final_version {V : Obj β} (v : Version h (d.H a) (obj h l) V)
    (e : ∀ t ≥ b, Version h (d.H t) (obj h l) V)
    (f : d.Fires c u) (s : a ≤ u) : l ≤ c := by
  by_contra! lt
  have m := e (max b (next h u)) (le_max_left _ _)
  have z := (m (d.row u)).mpr
    ⟨d.present ((next_gt h u).trans_le (le_max_right b (next h u))), f.1, by rw [f.2, obj_mem]; exact lt⟩
  obtain ⟨t, y, eq⟩ := d.read ((v _).mp z).1
  have r := congrArg fst eq
  rw [time, time, obj_eq] at r
  exact y.not_ge (r ▸ s)

theorem retained {V p : Obj β} (v : Version h (d.H a) (obj h l) V)
    (e : ∀ t ≥ b, Version h (d.H t) (obj h l) V) (f : d.Fires l a)
    (g : data (d.row a) = event p (input h l j V) U)
    (compat : Compatible h d.ℓ (obj h a) (d.H a) (fst p) U)
    (m : Mem (pair x y) U) (z : Cancel h d.R (fst p) x t) :
    Mem y (d.ℓ t) := by
  obtain ⟨u, k, r, _, ⟨ru, j, jk, fire⟩, _, eq, rfl, ne, first⟩ := d.cancel_cases z
  rcases lt_trichotomy u a with early | rfl | late
  · have w := (obj_mem h _ _).mpr early
    have q := compat (obj h u) w (pair x y) m
    rw [inc_obj, d.prefix_eq ((next_le h _ _).mpr early), fst_pair, snd_pair] at q
    apply q
    have t := z.2.2
    rw [stamp, fst_pair, snd_pair] at t
    exact t
  · apply False.elim
    apply ne
    rw [g, event, snd_pair, fst_pair]
  · have kj := (d.final_version v e fire late.le).trans jk
    by_cases le : r ≤ a
    · exact (first ⟨a, late, le, l, kj, f⟩).elim
    have row : RowAt (d.H r) (obj h a) (d.w a) := d.present (lt_of_not_ge le)
    rw [record] at g
    rw [eq] at m
    exact (OmegaRun.no_cycle row g m).elim

def Finished (Y : Obj β) := ∃ n H, d.R n H ∧ Named h H Y

theorem finished_strict : StrictPredicate Mem d.Finished := by
  have y := (@Term.coord (Obj β) 1 0).lift.lift
  have n := (Term.last (v := coords (α := Obj β) 1)).lift
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  exact ((d.cert.strict.apply n .last).conj
    (SigmaOne.matrix (bounded_named h Term.last.simple y.simple)).strict).ex.ex

theorem finished_iff {Y : Obj β} :
    d.Finished Y ↔ ∃ a, RealAction h (d.row a) ∧ fst (data (d.row a)) = Y := by
  constructor
  · rintro ⟨n, H, p, z, m, e⟩
    obtain ⟨a, rfl⟩ := of_cut h (d.cert.domain _ _ p)
    obtain rfl := d.at_time a p
    obtain ⟨t, _, rfl⟩ := d.read m
    exact ⟨t, e⟩
  · rintro ⟨a, e⟩
    exact ⟨_, _, d.valid (next h a), _, d.present (next_gt h a), e⟩

theorem success {V e : Obj β}
    (g : d.B.J j (pair i (pair (oneObj h) e)))
    (v : ∀ t ≥ b, Version h (d.H t) (obj h l) V)
    (yes : d.Finished (input h l j V)) :
    ∃ U w, ¬ SectionOfCode h e (triple (tagSupport (input h l j V) W) U w) ∧
      positive (Oracle h W d.R d.ℓ i) U := by
  obtain ⟨a, f, y⟩ := d.finished_iff.mp yes
  have u : d.Fires l a := ⟨f.1, by rw [key, loc, y, input, fst_pair, fst_pair]⟩
  obtain ⟨p, U, w, z, r, m⟩ := d.action f
  rw [loc, y, input, fst_pair, snd_pair] at z
  obtain rfl := d.B.listed.single _ _ _ z g
  rw [y] at m r
  obtain ⟨_, ver, _, test⟩ := r
  rw [input, fst_pair, fst_pair, snd_pair] at ver
  have ne : oneObj h ≠ zeroObj h := (zero_ne_one h).symm
  simp only [Check, snd_pair, fst_pair, ne, false_and, false_or] at test
  obtain ⟨_, mask, q, ok⟩ := test
  refine ⟨U, w, q, fun z nz => ?_⟩
  obtain ⟨r, j⟩ := mask z nz
  refine ⟨_, _, r, j, fun w off => ?_⟩
  have t := d.retained (x := fst z) (y := snd z) (t := w) ver v u m
  rw [fst_pair] at t
  exact t ok (by rw [← r]; exact nz) off

theorem finish {V e : Obj β} (en : d.Enabled (obj h l) j)
    (g : d.B.J j (pair i (pair (oneObj h) e)))
    (v : ∀ t ≥ b, Version h (d.H t) (obj h l) V)
    (yes : ∃ U w, ¬ SectionOfCode h e (triple (tagSupport (input h l j V) W) U w) ∧
      positive (Oracle h W d.R d.ℓ i) U) : d.Finished (input h l j V) := by
  obtain ⟨U, w, z, p⟩ := yes
  refine d.finished_iff.mpr (d.trigger (U := U) (w := w) g en v ?_)
  intro a _
  apply Or.inr
  simp only [fst_pair, snd_pair]
  exact ⟨(zero_ne_one h).symm, d.mask p, z, d.compatible a p⟩

theorem answers (i : Bool) :
    OppositeAnswers h W d.Finished (d.sides i) := by
  intro e
  obtain ⟨l, j, g, en⟩ := d.assign (pair (boolObj h i) (pair (oneObj h) e))
  obtain ⟨b, V, _, v⟩ := d.steady l ((cut_point h _).mp en.1)
  exact ⟨input h l j V, d.success g v, d.finish en g v⟩

end Run
end Priority
end OrdinalRecursion.Splitting
