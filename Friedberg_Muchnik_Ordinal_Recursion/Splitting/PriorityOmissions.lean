module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PrioritySchedule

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

noncomputable def issued (l a : StrictCofinalityIndex β) (q : Obj β) :=
  name (pair (obj h l) q) (obj h a) (d.H a)

def Kills (l a u : StrictCofinalityIndex β) :=
  a ≤ u ∧ ∃ j ≤ l, d.Fires j u

theorem first_iff (l a u : StrictCofinalityIndex β) :
    Earlier h (d.H u) (obj h a) (obj h l) ↔ ∃ v < u, d.Kills l a v := by
  constructor
  · rintro ⟨z, m, act, t, p⟩
    obtain ⟨v, y, rfl⟩ := d.read m
    obtain ⟨j, x⟩ := d.priority act
    rw [time, obj_mem] at t
    rw [x.2, obj_mem] at p
    exact ⟨v, y, le_of_not_gt t, j, le_of_not_gt p, x⟩
  · rintro ⟨v, y, t, j, p, x⟩
    exact ⟨_, d.present y, x.1, by rw [time, obj_mem]; exact t.not_gt,
      by rw [x.2, obj_mem]; exact p.not_gt⟩

noncomputable def stamp (u : StrictCofinalityIndex β) := pair (obj h u) (d.H (next h u))

theorem cancel_at (f : d.Kills l a u) (r : l < a)
    (first : ¬ ∃ v < u, d.Kills l a v) (ne : fst (snd (data (d.row u))) ≠ i) :
    Cancel h d.R i (d.issued l a q) (d.stamp u) := by
  obtain ⟨b, j, m, y⟩ := f
  unfold Cancel stamp
  rw [fst_pair, snd_pair, inc_obj]
  refine ⟨d.valid _, rfl, d.row u, d.present (next_gt h _), y.1, d.time _, ne,
    obj h a, ?_, obj h l, (obj_mem h _ _).mpr r, ?_, ?_, ?_⟩
  · rw [inc_obj, obj_mem, below_next]; exact b
  · rw [y.2, obj_mem]; exact m.not_gt
  · rw [d.prefix_eq ((next_gt h u).le), first_iff]; exact first
  · rw [d.prefix_eq (b.trans ((next_gt h _).le)), issued, name, fst_pair, snd_pair]; rfl

theorem cancel_cases (m : Cancel h d.R i x y) :
    ∃ u l a q, d.Kills l a u ∧ l < a ∧ x = d.issued l a q ∧ y = d.stamp u ∧
      fst (snd (data (d.row u))) ≠ i ∧ ¬ ∃ v < u, d.Kills l a v := by
  obtain ⟨f, eq, g⟩ := m
  have c := (d.cert.domain _ _ f).of_mem ((mem_inc h).mpr (.inr rfl))
  obtain ⟨u, t⟩ := of_cut h c
  rw [t, inc_obj] at f
  have b := d.at_time _ f
  rw [t, b] at g
  obtain ⟨z, m, act, time, side, r, n, k, v, no, early, e⟩ := g
  rw [inc_obj] at n
  obtain ⟨a, rfl⟩ := of_cut h ((obj_cut h _).of_mem n)
  obtain ⟨l, rfl⟩ := of_cut h ((obj_cut h _).of_mem v)
  obtain ⟨j, _, rfl⟩ := d.read m
  rw [d.time, obj_eq] at time
  subst j
  obtain ⟨j, p⟩ := d.priority act
  rw [p.2, obj_mem] at no
  rw [d.prefix_eq ((next_gt h u).le), first_iff] at early
  have au := (below_next h _ _).mp ((obj_mem h _ _).mp n)
  rw [d.prefix_eq (au.trans ((next_gt h u).le))] at e
  exact ⟨u, l, a, snd (fst x), ⟨au, j, le_of_not_gt no, p⟩, (obj_mem h _ _).mp v, e,
    eq.trans (congrArg₂ pair t b), side, early⟩

theorem hit (r : l < a) (v : ∃ u, d.Kills l a u) :
    ∃ i : Bool, ∃ w, Cancel h d.R (boolObj h i) (d.issued l a q) w := by
  classical
  let u := wellFounded_lt.min {t | d.Kills l a t} v
  have f : d.Kills l a u := wellFounded_lt.min_mem {t | d.Kills l a t} v
  have first : ¬ ∃ t < u, d.Kills l a t := fun ⟨t, m, k⟩ => wellFounded_lt.not_lt_min {t | d.Kills l a t} k m
  by_cases eq : fst (snd (data (d.row u))) = zeroObj h
  · exact ⟨true, _, d.cancel_at f r first (fun e => zero_ne_one h (eq.symm.trans e))⟩
  · exact ⟨false, _, d.cancel_at f r first eq⟩

theorem intact (no : ¬ ∃ u, d.Kills l a u) (i : Obj β) :
    ¬ ∃ w, Cancel h d.R i (d.issued l a q) w := by
  rintro ⟨w, f⟩
  obtain ⟨u, l', a', _, g, _, e, _⟩ := d.cancel_cases f
  simp only [issued, name, Eval.pair_eq, obj_eq] at e
  obtain ⟨⟨rfl, _⟩, rfl, _⟩ := e
  exact no ⟨u, g⟩

theorem cancel_prefix (p : u < a)
    (r : Retired h (cut (inc h (obj h u)) (d.H a)) (obj h u) i m) :
    Cancel h d.R i m (pair (obj h u) (cut (inc h (obj h u)) (d.H a))) := by
  unfold Cancel
  rw [fst_pair, snd_pair]
  exact ⟨by rw [inc_obj, d.prefix_eq ((next_le h _ _).mpr p)]; exact d.valid _, rfl, r⟩

theorem compatible (a : StrictCofinalityIndex β) (p : positive (Oracle h W d.R d.ℓ i) U) :
    Compatible h d.ℓ (obj h a) (d.H a) i U := by
  intro j m z v r
  obtain ⟨u, rfl⟩ := of_cut h ((obj_cut h a).of_mem m)
  obtain ⟨x, y, rfl, _, f⟩ := p z v
  rw [fst_pair] at r
  rw [snd_pair]
  exact f _ (d.cancel_prefix ((obj_mem h _ _).mp m) r)

theorem mask (p : positive (Oracle h W d.R d.ℓ i) U) :
    Mask W U := by
  intro z m
  obtain ⟨x, y, rfl, t, _⟩ := p z m
  rw [fst_pair, snd_pair]
  exact ⟨rfl, t⟩

end Run
end Priority
end OrdinalRecursion.Splitting
