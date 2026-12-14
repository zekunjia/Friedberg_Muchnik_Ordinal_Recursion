module

public import Friedberg_Muchnik_Ordinal_Recursion.LongBig
public import Friedberg_Muchnik_Ordinal_Recursion.LongEventView
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Long.Labels

@[expose] public section

open Order Ordinal ZFSet Schedule High

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β} (t : Labels h l ρ)
    {Γ : Type (u+1)} {v : Scope Γ (Obj β)}
    {Y B Q M I V K X A N R J E : Γ → Obj β} {U : Γ → Input β}

def HasOuter (y b V : Obj β) : Prop :=
  ∃ a, Cut (theta β) a ∧ ∃ W, Mem W (Marked.carrier h l) ∧ t.Spec y b (t.sourceAt y b) a W V

noncomputable def outerReport (y b : Obj β) : Obj β :=
  lookup h (Marked.carrier h l) (t.HasOuter y b)

noncomputable def innerReport (y b : Obj β) : Obj β :=
  t.reportAt y b (t.sourceAt y b)

theorem simple_hasOuter (y : Simple v Y) (b : Simple v B) (f : Simple v V) :
    Bounded Mem v (fun w => t.HasOuter (Y w) (B w) (V w)) :=
  (Term.param (point h (theta_mCardinal h l).1)).simple.bex
    ((Term.param (Marked.carrier h l)).simple.bex
      (t.simple_spec y.lift.lift b.lift.lift (t.simple_sourceAt y b).lift.lift
        (Term.last (v := v)).lift.simple Term.last.simple f.lift.lift))

theorem simple_outerReport (y : Simple v Y) (b : Simple v B) :
    Simple v (fun w => t.outerReport (Y w) (B w)) :=
  Simple.lookup h (p := fun w => t.HasOuter (Y w) (B w)) (Term.param _).simple
    (t.simple_hasOuter y.lift b.lift Term.last.simple)

theorem outerReport_eq {y : Block β} {b : Set.Iio ρ} (p : t.valid y b) :
    t.outerReport (blockObj h y) (t.labelObj b) = t.outer y b := by
  refine lookup_eq h (t.reports_small y b).2 ?_ ?_
  · refine ⟨_, blockObj_cut h (t.arg y b), _, (t.reports_small y b).1, ?_⟩
    rw [t.sourceAt_eq p]
    exact t.spec p
  · rintro _ _ ⟨_, _, _, _, a⟩
    exact (t.spec_iff.mp a).2.2.2.2

theorem innerReport_eq {y : Block β} {b : Set.Iio ρ} (p : t.valid y b) :
    t.innerReport (blockObj h y) (t.labelObj b) = t.inner y b := by
  rw [innerReport, t.sourceAt_eq p, t.reportAt_eq p]

def IsTag (_ : Labels h l ρ) (k : Obj β) : Prop :=
  k = Eval.tag h 0 ∨ k = Eval.tag h 1 ∨ k = Eval.tag h 2 ∨ k = Eval.tag h 3 ∨ k = Eval.tag h 4

theorem tag_iff {k : Obj β} : t.IsTag k ↔ ∃ j : Fin 5, k = Eval.tag h j.val := by
  constructor
  · rintro (p|p|p|p|p)
    · exact ⟨0, p⟩
    · exact ⟨1, p⟩
    · exact ⟨2, p⟩
    · exact ⟨3, p⟩
    · exact ⟨4, p⟩
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp [IsTag]

def ValidFields (k x a n r j : Obj β) : Prop :=
  t.IsTag k ∧ Cut (theta β) x ∧ Cut ρ a ∧
  Cut (OrdinalRecursion.kappa β) n ∧ Cut (OrdinalRecursion.kappa β) r ∧
  Cut (OrdinalRecursion.kappa β) j

def Reviewed (y b m i k x a n r j : Obj β) : Prop :=
  ((Mem x y ∧ (Mem m n ∨ (t.marked ∧ m = n))) ∨
    (t.marked ∧ x = y ∧ Mem a b ∧ (Mem m n ∨ m = n))) ∧
  ((Mem x y ∧ Mem (t.outerAt k x a n r j i) (t.outerReport y b)) ∨
    (t.marked ∧ x = y ∧ Mem (t.innerAt k a n r j i) (t.innerReport y b)))

def Excludes (y b q m i e : Obj β) : Prop :=
  e = bigKey q i (field 2 e) (field 3 e) (field 4 e) (field 5 e) (field 6 e) (lastIndex e) ∧
    t.ValidFields (field 2 e) (field 3 e) (field 4 e) (field 5 e) (field 6 e) (lastIndex e) ∧
    t.Reviewed y b m i (field 2 e) (field 3 e) (field 4 e) (field 5 e) (field 6 e) (lastIndex e)

def Clear (u : Input β) (y b q : Obj β) : Prop :=
  ∀ e, Mem e u.big → ¬t.Excludes y b q u.time u.dst e

theorem simple_validFields (k : Simple v K) (x : Simple v X) (a : Simple v A)
    (n : Simple v N) (r : Simple v R) (j : Simple v J) :
    Bounded Mem v (fun w => t.ValidFields (K w) (X w) (A w) (N w) (R w) (J w)) := by
  have eq := fun m => k.eq (Term.param (Eval.tag h m)).simple
  have tag := (eq 0).disj ((eq 1).disj ((eq 2).disj ((eq 3).disj (eq 4))))
  have d := (kappa_spec h).1.trans (projectum_le h)
  exact tag.conj ((simple_cut h (theta_mCardinal h l).1.le x).conj
    ((simple_cut h t.card.1.le a).conj ((simple_cut h d n).conj
      ((simple_cut h d r).conj (simple_cut h d j)))))

theorem simple_reviewed (y : Simple v Y) (b : Simple v B) (m : Simple v M)
    (i : Simple v I) (k : Simple v K) (x : Simple v X) (a : Simple v A)
    (n : Simple v N) (r : Simple v R) (j : Simple v J) :
    Bounded Mem v (fun w => t.Reviewed (Y w) (B w) (M w) (I w) (K w) (X w)
      (A w) (N w) (R w) (J w)) := by
  have f := const_bounded (v := v) h t.marked
  have o := (t.simple_outerAt k x a n r j i).mem (t.simple_outerReport y b)
  have g := (t.simple_innerAt k a n r j i).mem (t.simple_reportAt y b (t.simple_sourceAt y b))
  exact (((x.mem y).conj ((m.mem n).disj (f.conj (m.eq n)))).disj
    (f.conj ((x.eq y).conj ((a.mem b).conj ((m.mem n).disj (m.eq n)))))).conj
      (((x.mem y).conj o).disj (f.conj ((x.eq y).conj g)))

theorem simple_excludes (y : Simple v Y) (b : Simple v B) (q : Simple v Q)
    (m : Simple v M) (i : Simple v I) (e : Simple v E) :
    Bounded Mem v (fun w => t.Excludes (Y w) (B w) (Q w) (M w) (I w) (E w)) := by
  have k := simple_field 2 e
  have x := simple_field 3 e
  have a := simple_field 4 e
  have n := simple_field 5 e
  have r := simple_field 6 e
  have j := simple_snd (simple_snd (simple_snd (simple_snd (simple_snd (simple_snd (simple_snd e))))))
  have z := Eval.simple_pair q (Eval.simple_pair i (Eval.simple_pair k
    (Eval.simple_pair x (Eval.simple_pair a (simple_trip n r j)))))
  exact (e.eq z).conj ((t.simple_validFields k x a n r j).conj
    (t.simple_reviewed y b m i k x a n r j))

theorem simple_clear (u : Input.SimpleFields v U) (y : Simple v Y) (b : Simple v B)
    (q : Simple v Q) :
    Bounded Mem v (fun w => t.Clear (U w) (Y w) (B w) (Q w)) :=
  u.big.ball (t.simple_excludes y.lift b.lift q.lift u.time.lift u.dst.lift Term.last.simple).neg

theorem clear_congr {u v : Input β} {y b q : Obj β} (et : u.time = v.time)
    (ed : u.dst = v.dst) (eg : u.big = v.big) :
    t.Clear u y b q ↔ t.Clear v y b q := by
  rw [Clear, Clear, et, ed, eg]

end
end OrdinalRecursion.Long.Labels
