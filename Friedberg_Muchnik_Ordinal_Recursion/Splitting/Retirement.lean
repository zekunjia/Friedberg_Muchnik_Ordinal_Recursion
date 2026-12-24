module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PriorityEvents
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Positive
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Visibility

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Priority

open High Eval Decision

variable (h : IsSuccLimit β) {R E : Obj β → Obj β → Prop} {ℓ : Obj β → Obj β}
  {i j k m n s t q r x y z P U H G : Obj β}

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d e f : Γ → Obj β}

def Retired (H j i m : Obj β) :=
  ∃ z, Mem z H ∧ Active h z ∧ fst z = j ∧ fst (snd (data z)) ≠ i ∧
    ∃ r, Mem r (inc h j) ∧ ∃ k, Mem k r ∧ ¬ Mem k (key z) ∧
      ¬ Earlier h (cut j H) r k ∧ m = name (pair k (snd (fst m))) r (cut r H)

theorem bounded_retired (u : Simple v a) (t : Simple v b) (w : Simple v c) (m : Simple v d) :
    Bounded Mem v (fun g => Retired h (a g) (b g) (c g) (d g)) := by
  have z := (Term.last (v := v)).simple
  have r := (Term.last (v := Bind v)).simple
  have k := (Term.last (v := Bind (Bind v))).simple
  have off := (bounded_earlier h (simple_cut t u).lift.lift.lift r.lift k).neg
  have n := simple_pair (simple_pair k (simple_snd (simple_fst m.lift.lift.lift)))
    (simple_pair r.lift (simple_cut r.lift u.lift.lift.lift))
  have l := (k.mem (simple_key z.lift.lift)).neg.conj (off.conj (m.lift.lift.lift.eq n))
  have i := ((simple_fst (simple_snd (simple_data z))).eq w.lift).neg
  exact u.bex ((bounded_active h z).conj (((simple_fst z).eq t.lift).conj
    (i.conj ((simple_inc h t.lift).bex (r.bex l)))))

def Cancel (R : Obj β → Obj β → Prop) (i m w : Obj β) :=
  R (inc h (fst w)) (snd w) ∧ w = pair (fst w) (snd w) ∧ Retired h (snd w) (fst w) i m

theorem native_cancel (n : Native2 Mem (fun i H => ¬ R i H)) (i : Obj β) :
    Native2 Mem (fun m w => ¬ Cancel h R i m w) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have w := (@Term.coord (Obj β) 2 1).simple
  have j := simple_fst w
  have y := simple_snd w
  have t := bounded_retired h y j (Term.param i).simple (Term.coord 0).simple
  exact ((n.on_simple (simple_inc h j) y).disj
    (.matrix ((w.eq (simple_pair j y)).conj t).neg)).congr fun _ =>
      (not_and_or).symm

def Mask (W U : Obj β) :=
  ∀ z, Mem z U → z = pair (fst z) (snd z) ∧ Mem (snd z) W

def Compatible (ℓ : Obj β → Obj β) (n H i U : Obj β) :=
  ∀ j, Mem j n → ∀ z, Mem z U → Retired h (cut (inc h j) H) j i (fst z) →
    Mem (snd z) (ℓ (pair j (cut (inc h j) H)))

theorem bounded_mask (W : Obj β) (u : Simple v a) :
    Bounded Mem v (fun w => Mask W (a w)) := by
  have z := (Term.last (v := v)).simple
  exact u.ball ((z.eq (simple_pair (simple_fst z) (simple_snd z))).conj
    ((simple_snd z).mem (Term.param W).simple))

theorem violation_native (l : Native2 Mem (fun j y => ℓ j = y))
    (u : Simple v a) (t : Simple v b) (p : Simple v c) (q : Simple v d) :
    SigmaOne Mem v (fun w => ¬ Compatible h ℓ (a w) (b w) (c w) (d w)) := by
  have j := (Term.last (v := v)).simple
  have H := simple_cut (simple_inc h j) t.lift
  have z := (Term.last (v := Bind v)).simple
  have y := (Term.last (v := Bind (Bind v))).simple
  have g := l.on_simple (simple_pair j H).lift.lift y
  have r := bounded_retired h H.lift j.lift p.lift.lift (simple_fst z)
  have m := ((simple_snd z.lift).mem y).neg
  have b := (SigmaOne.matrix (q.lift.lift.mem_term .last)).conj
    ((SigmaOne.matrix r).conj ((g.conj (.matrix m)).ex))
  apply ((SigmaOne.matrix (u.lift.mem_term .last)).conj b.ex).ex.congr
  intro w
  constructor
  · rintro ⟨j, m, z, a, b, y, r, no⟩ all
    exact no (r ▸ all j m z a b)
  · intro no
    unfold Compatible at no
    push Not at no
    obtain ⟨j, m, z, y, u, d⟩ := no
    exact ⟨j, m, z, y, u, _, rfl, d⟩

variable {W : Obj β}

def Oracle (W : Obj β) (R : Obj β → Obj β → Prop) (ℓ : Obj β → Obj β) (i z : Obj β) :=
  ∃ m t, z = pair m t ∧ Mem t W ∧ ∀ w, Cancel h R i m w → Mem t (ℓ w)

theorem oracle_pair :
    Oracle h W R ℓ i (pair m t) ↔ Mem t W ∧ ∀ w, Cancel h R i m w → Mem t (ℓ w) := by
  refine ⟨?_, fun a => ⟨m, t, rfl, a⟩⟩
  rintro ⟨u, v, e, a⟩
  obtain ⟨rfl, rfl⟩ := pair_eq.mp e
  exact a

structure Delay (W : Obj β) (ℓ : Obj β → Obj β) : Prop where
  native : Native2 Mem (fun j y => ℓ j = y)
  miss : ∀ j, ∃ t, Mem t W ∧ ¬ Mem t (ℓ j)
  works : ∀ R : Obj β → Obj β → Prop, Native2 Mem (fun n H => ¬ R n H) →
    ∀ i, Native1 Mem (Oracle h W R ℓ i)

theorem delay (pc : projectum β ≤ sigmaOneCof β) (c : sigmaOneCof β < β) :
    ∃ ℓ, Delay h (point h c) ℓ := by
  obtain ⟨ℓ, n, cut, d⟩ := omit_tail h pc
  refine ⟨ℓ, n, fun j => ⟨ℓ j, cut j, ZFSet.mem_irrefl _⟩, fun R b i => ?_⟩
  have z : Native3 Mem (fun _ _ t => (ops h).empty = t) := .matrix (.eq (.param _) (.coord 2))
  have a := d (Cancel h R i) (fun _ _ => (ops h).empty) (native_cancel h b i) z
  have good : Native2 Mem (fun m t => Cut (sigmaOneCof β) t ∧ ∀ w, Cancel h R i m w →
      Mem t (ℓ w)) := a.congr fun _ => and_congr_right fun _ =>
    ⟨fun y w t => (y w t).resolve_right ((ops h).empty_spec _), fun y w t => .inl (y w t)⟩
  exact good.pack_pairs

theorem full_row (d : Delay h W ℓ) :
    positive (Oracle h W R ℓ i) (tagSupport m W) ↔ ¬ ∃ w, Cancel h R i m w := by
  constructor
  · rintro p ⟨w, a⟩
    obtain ⟨t, mt, v⟩ := d.miss w
    have u := p (pair m t) (mem_tagSupport.mpr ⟨_, mt, rfl⟩)
    exact v ((oracle_pair h).mp u |>.2 w a)
  · intro no z y
    obtain ⟨t, u, rfl⟩ := mem_tagSupport.mp y
    exact (oracle_pair h).mpr ⟨u, fun w a => (no ⟨w, a⟩).elim⟩

end Priority
end OrdinalRecursion.Splitting
