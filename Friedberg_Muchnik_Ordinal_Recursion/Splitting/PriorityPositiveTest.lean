module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PriorityTrigger
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PriorityBounds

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

variable {h : IsSuccLimit β} {W : Obj β} (d : Run h W)
  {a b c l u : StrictCofinalityIndex β}

def Quiet (h : IsSuccLimit β) (H k : Obj β) :=
  ¬ ∃ z, Mem z H ∧ RealAction h z ∧ loc z = k

def Issue (P m : Obj β) :=
  ∃ r H y, d.R r H ∧ Mem (fst (fst m)) r ∧ Cut (tau β) (fst (fst m)) ∧
    Current h H (fst (fst m)) y ∧ Mem (snd (fst m)) y ∧
    d.B.J (snd (fst m)) (pair (oneObj h) (pair (zeroObj h) P)) ∧
    Quiet h H (fst m) ∧ m = name (pair (fst (fst m)) (snd (fst m))) r H

theorem issue_strict : StrictGraph Mem d.Issue := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let v := coords (α := Obj β) 2
  have p (i : Fin 2) := (@Term.coord (Obj β) 2 i).lift.lift.lift
  have r := (Term.last (v := v)).lift.lift
  have H := (Term.last (v := Bind v)).lift
  have y := Term.last (v := Bind (Bind v))
  have z := (Term.last (v := Bind (Bind (Bind v)))).simple
  have q := simple_fst (p 1).simple
  have k := simple_fst q
  have j := simple_snd q
  have n := (H.simple.bex ((bounded_real h z).conj ((simple_loc z).eq q.lift))).neg
  have o := simple_pair (Term.param (oneObj h)).simple
    (simple_pair (Term.param (zeroObj h)).simple (p 0).simple)
  have e := (p 1).simple.eq (simple_pair (simple_pair k j) (simple_pair r.simple H.simple))
  have a : StrictGraph Mem d.B.J := by
    have c := @Term.coord (Obj β) 2
    exact (SigmaTwo.rejection (d.B.native.apply (c 0).lift (c 1).lift .last)).ex.congr
      fun _ => (d.B.test _ _).symm
  have t := (a.on_simple j o).conj (SigmaOne.matrix (n.conj e)).strict
  have u : Matrix3 (fun i _ _ : Obj β => Cut (tau β) i) := Bounded.cut h (tau_cap h) (.coord 0)
  have g := (SigmaOne.matrix (bounded_current h H.simple k y.simple)).strict
  exact ((d.cert.strict.apply r H).conj ((SigmaOne.matrix (k.mem r.simple)).strict.conj
    ((SigmaOne.matrix (simple_matrix u k k k)).strict.conj
      (g.conj ((SigmaOne.matrix (j.mem y.simple)).strict.conj t))))).ex.ex.ex

theorem quiet (e : d.B.J j (pair (oneObj h) (pair (zeroObj h) P)))
    (p : positive (diagonal h) P) (l a : StrictCofinalityIndex β) :
    Quiet h (d.H a) (pair (obj h l) j) := by
  rintro ⟨z, v, u, y⟩
  obtain ⟨t, _, rfl⟩ := d.read v
  obtain ⟨_, _, w, c, f, _⟩ := d.action u
  rw [y, snd_pair] at c
  obtain rfl := d.B.listed.single _ _ _ c e
  have k := f.2.2.2
  simp only [Check, fst_pair, snd_pair, ne_eq, not_true_eq_false, false_and, or_false,
    true_and] at k
  exact k.2 (p w k.1)

theorem fire_of_false (e : d.B.J j (pair (oneObj h) (pair (zeroObj h) P)))
    (en : d.Enabled (obj h l) j) (no : ¬ positive (diagonal h) P) :
    ∃ t, RealAction h (d.row t) ∧ loc (d.row t) = pair (obj h l) j := by
  unfold positive at no
  push Not at no
  obtain ⟨x, m, bad⟩ := no
  obtain ⟨b, V, _, v⟩ := d.steady l ((cut_point h _).mp en.1)
  obtain ⟨a, q, y⟩ := d.trigger (U := P) (w := x) e en v (fun _ _ =>
    .inl (by simp only [fst_pair, snd_pair]; exact ⟨trivial, m, bad⟩))
  exact ⟨a, q, by rw [loc, y, input, fst_pair]⟩

def sides (i : Bool) := Oracle h W d.R d.ℓ (boolObj h i)

theorem positive_diagonal_iff (P : Obj β) :
    positive (diagonal h) P ↔ ∃ m, d.Issue P m ∧
      positive (d.sides false) (tagSupport m W) ∧
      positive (d.sides true) (tagSupport m W) := by
  constructor
  · intro p
    obtain ⟨l, j, e, c, y, m, b, f⟩ := d.assign (pair (oneObj h) (pair (zeroObj h) P))
    obtain ⟨s, bound⟩ := d.bound l ((cut_point h _).mp c)
    obtain ⟨r, _, t⟩ := d.current_stable c f
    let a := max (max s r) (next h l)
    have lt : l < a := (next_gt h _).trans_le (le_max_right _ _)
    have u : ¬ ∃ t, d.Kills l a t := by
      rintro ⟨t, w, j, n, f⟩
      exact bound j n t (((le_max_left s r).trans (le_max_left _ _)).trans w) f

    refine ⟨d.issued l a j, ?_, (full_row h d.lag).mpr (d.intact u _),
      (full_row h d.lag).mpr (d.intact u _)⟩
    unfold Issue issued name
    simp only [fst_pair, snd_pair]
    exact ⟨_, _, y, d.valid a, (obj_mem h _ _).mpr lt, c,
      t a ((le_max_right _ _).trans (le_max_left _ _)), m, e, d.quiet e p l a, rfl⟩
  · rintro ⟨o, ⟨r, H, y, v, m, c, t, u, e, q, eq⟩, x, z⟩
    obtain ⟨a, rfl⟩ := of_cut h (d.cert.domain _ _ v)
    obtain rfl := d.at_time a v
    have locEq : fst o = pair (fst (fst o)) (snd (fst o)) :=
      (congrArg fst eq).trans (fst_pair _ _)
    obtain ⟨l, g⟩ := of_cut h ((obj_cut h a).of_mem m)
    rw [g] at c m t eq locEq
    have no : ¬ ∃ v, d.Kills l a v := by
      intro kill
      obtain ⟨i, r⟩ := d.hit (q := snd (fst o)) ((obj_mem h _ _).mp m) kill
      have s : o = d.issued l a (snd (fst o)) := eq
      have bad : ∃ w, Cancel h d.R (boolObj h i) o w := s.symm ▸ r
      cases i
      · exact (full_row h d.lag).mp x bad
      · exact (full_row h d.lag).mp z bad
    by_contra bad
    obtain ⟨v, w, s⟩ := d.fire_of_false e (d.enabled_of_no_kill c t u no) bad
    have av : a ≤ v := le_of_not_gt fun y => q ⟨_, d.present y, w, s.trans locEq.symm⟩
    exact no ⟨v, av, l, le_rfl, w.1, by rw [key, s, fst_pair]⟩

end Run
end Priority
end OrdinalRecursion.Splitting
