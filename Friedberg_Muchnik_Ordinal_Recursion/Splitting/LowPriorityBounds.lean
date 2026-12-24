module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPrioritySchedule

@[expose] public section

namespace OrdinalRecursion.Splitting.LowPriority.Setup

open Ordinal Order High Decision Single Addresses Eval Schedule Approximation Splitting.Priority

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {low : sigmaOneCof β < projectum β}
  (d : Setup h low) {a b c l u : StrictCofinalityIndex β}
  {k j y t : Obj β}

def AtLabel (k b j t : Obj β) :=
  ¬ Mem t b ∧ ∃ n G, d.R n G ∧ ∃ z, Mem z G ∧
    Active h z ∧ loc z = pair k j ∧ fst z = t

theorem label_strict (k b : Obj β) : StrictGraph Mem (d.AtLabel k b) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have t := @Term.coord (Obj β) 2
  have n := (Term.last (v := coords (α := Obj β) 2)).lift
  have z := (Term.last (v := Bind (Bind (coords (α := Obj β) 2)))).simple
  have q := (simple_loc z).eq (simple_pair (Term.param k).simple (t 0).lift.lift.lift.simple)
  have p := Term.last.simple.bex ((bounded_active h z).conj
    (q.conj ((simple_fst z).eq (t 1).lift.lift.lift.simple)))
  exact (SigmaOne.matrix (Bounded.mem (t 1) (.param b)).neg).strict.conj
    (((d.strict.apply n .last).conj (SigmaOne.matrix p).strict).ex.ex)

theorem label_iff :
    d.AtLabel (obj h l) (obj h b) j (obj h a) ↔
      b ≤ a ∧ d.Fires l a ∧ loc (d.row a) = pair (obj h l) j := by
  rw [AtLabel, obj_mem, not_lt]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨n, G, v, z, m, p, e, t⟩
    obtain ⟨r, rfl⟩ := of_cut h (v.1)
    obtain rfl := d.at_time r v
    obtain ⟨s, _, rfl⟩ := d.read m
    rw [time, obj_eq] at t
    subst s
    exact ⟨⟨p, by rw [key, e, fst_pair]⟩, e⟩
  · exact fun ⟨f, e⟩ => ⟨_, _, d.valid (next h a), _, d.present (next_gt h a), f.1, e, d.time a⟩

theorem real (q : d.Fires l a) (f : d.B.F (obj h l) (obj h a) y)
    (g : Current h (d.H a) (obj h l) y) :
    RealAction h (d.row a) ∧ loc (d.row a) = pair (obj h l) (snd (loc (d.row a))) ∧
      Mem (snd (loc (d.row a))) y := by
  have r : RealAction h (d.row a) :=
    ⟨q.1, fun m => d.marker_changes ⟨q.1, m, q.2⟩ f g⟩
  obtain ⟨_, _, _, u⟩ := d.cases_active q.1
  obtain ⟨v, _, _, _, _, p, _⟩ := u.resolve_left fun e => r.2 e.1.2.1
  rw [q.2] at v
  obtain rfl := d.current_unique v g
  exact ⟨r, p.1.trans (congrArg (fun z => pair z _) q.2), p.2.1⟩

theorem different (x : d.Fires l a) (p : RealAction h (d.row a))
    (r : RealAction h (d.row c)) (v : a < c)
    (none : ∀ j < l, ∀ t ≥ a, ¬ d.Fires j t) :
    loc (d.row a) ≠ loc (d.row c) := by
  intro eq
  obtain ⟨_, _, _, _, m, _⟩ := d.action p
  obtain ⟨_, _, _, _, n, _⟩ := d.action r
  have z : key (d.row c) = obj h l := (congrArg fst eq.symm).trans x.2
  have u : Epoch h (d.H a) (obj h l) (snd (fst (data (d.row a)))) := x.2 ▸ m.2.1
  have y : Epoch h (d.H c) (obj h l) (snd (fst (data (d.row c)))) := z ▸ n.2.1
  have e := least_unique (d.same_epoch v.le u (by
    rintro ⟨j, s, t, i, _, w⟩
    exact none j s t i w)) y
  exact n.2.2.1 ⟨_, d.present v, p, m.1.trans ((congrArg₂ pair eq e).trans n.1.symm)⟩

theorem localized (l b : StrictCofinalityIndex β)
    (none : ∀ j < l, ∀ t ≥ b, ¬ d.Fires j t)
    (k : Cut (theta β) y)
    (f : ∀ t ≥ b, d.B.F (obj h l) (obj h t) y)
    (g : ∀ t ≥ b, Current h (d.H t) (obj h l) y) :
    ∃ a, ∀ t ≥ a, ¬ d.Fires l t := by
  obtain ⟨δ, m, rfl⟩ := (cut_iff h ((theta_le h (OrdinalRecursion.names h)).trans (projectum_le h)) _).mp k
  have a : ∀ i x y, Cut δ i → Cut (kappa β) x → Cut (kappa β) y →
      d.AtLabel (obj h l) (obj h b) i x → d.AtLabel (obj h l) (obj h b) i y → x = y := by
    have neq {j : Obj β} {a c : StrictCofinalityIndex β} (p : a < c)
        (e : d.AtLabel (obj h l) (obj h b) j (obj h a))
        (t : d.AtLabel (obj h l) (obj h b) j (obj h c)) : False := by
      obtain ⟨u, w, v⟩ := d.label_iff.mp e
      obtain ⟨r, s, q⟩ := d.label_iff.mp t
      exact d.different w (d.real w (f a u) (g a u)).1 (d.real s (f c r) (g c r)).1
        p (fun j l t m => none j l t (u.trans m)) (v.trans q.symm)
    intro j x y _ cx cy e t
    obtain ⟨u, rfl⟩ := of_cut h cx
    obtain ⟨v, rfl⟩ := of_cut h cy
    rcases lt_trichotomy u v with p|rfl|p
    · exact (neq p e t).elim
    · rfl
    · exact (neq p t e).elim
  obtain ⟨z, s, r⟩ := partial_bound h m d.short (d.label_strict (obj h l) (obj h b)) a
  refine ⟨max b ⟨z, s⟩, fun t v q => ?_⟩
  obtain ⟨u, w⟩ := max_le_iff.mp v
  obtain ⟨_, e, k⟩ := d.real q (f t u) (g t u)
  exact w.not_gt ((cut_point h _).mp
    (r _ _ k (obj_cut h t) (d.label_iff.mpr ⟨u, q, e⟩)))

theorem bound (l : StrictCofinalityIndex β) (t : l.val < tau β) :
    ∃ n, ∀ j ≤ l, ∀ s ≥ n, ¬ d.Fires j s := by
  have wf : WellFounded ((· < ·) : StrictCofinalityIndex β → _ → Prop) := wellFounded_lt
  induction l using wf.induction with
  | h l ih =>
    obtain ⟨n, e⟩ := Events.earlier h d.events l t (fun j v => by
      obtain ⟨b, g⟩ := ih j v (lt_trans (show j.val < l.val from v) t)
      exact ⟨b, g j le_rfl⟩)
    have m : Cut (tau β) (obj h l) := (cut_point h _).mpr t
    obtain ⟨y, k, b, f⟩ := d.B.stable _ m
    obtain ⟨a, r, g⟩ := d.current_stable m f
    obtain ⟨q, p⟩ := d.localized l (max n a)
      (fun j v t u => e j v t ((le_max_left _ _).trans u)) k
      (fun t u => f t (r.trans ((le_max_right _ _).trans u)))
      (fun t u => g t ((le_max_right _ _).trans u))
    refine ⟨max n q, fun j v t w => ?_⟩
    rcases v.lt_or_eq with l | eq
    · exact e j l t ((le_max_left _ _).trans w)
    · subst j
      exact p t ((le_max_right _ _).trans w)

theorem steady (k : StrictCofinalityIndex β) (t : k.val < tau β) :
    ∃ n V, (∀ j ≤ k, ∀ s ≥ n, ¬ d.Fires j s) ∧
      ∀ s ≥ n, Epoch h (d.H s) (obj h k) V := by
  obtain ⟨n, b⟩ := d.bound k t
  obtain ⟨V, v⟩ := (d.past n).epoch h (obj h k)
  refine ⟨n, V, b, fun s l => d.same_epoch l v ?_⟩
  exact fun ⟨j, y, r, m, _, t⟩ => b j y.le r m t

def Enabled (k j : Obj β) :=
  Cut (tau β) k ∧ ∃ y, Mem j y ∧ ∃ b : StrictCofinalityIndex β, ∀ a ≥ b, d.B.F k (obj h a) y

theorem assign (p : Obj β) :
    ∃ l : StrictCofinalityIndex β, ∃ j, d.B.J j p ∧ d.Enabled (obj h l) j := by
  obtain ⟨j, u⟩ := d.B.listed.onto p
  obtain ⟨k, c, y⟩ := d.B.large _ (d.B.listed.domain _ _ u)
  obtain ⟨l, rfl⟩ := of_cut h (show Cut (kappa β) k from
    toZFSet_subset_toZFSet_iff.mpr (Approximation.bound h) c)
  exact ⟨l, j, u, c, y⟩

theorem enabled_of_no_kill (m : Cut (tau β) (obj h l))
    (c : Current h (d.H a) (obj h l) y) (u : Mem j y)
    (no : ¬ ∃ t, a ≤ t ∧ ∃ j ≤ l, d.Fires j t) : d.Enabled (obj h l) j := by
  obtain ⟨x, _, b, f⟩ := d.B.stable _ m
  obtain ⟨r, _, g⟩ := d.current_stable m f
  have e : Current h (d.H (max r a)) (obj h l) y :=
    d.current_later c (le_max_right _ _) fun t le _ p =>
      no ⟨t, le, l, le_rfl, p.1, p.2.2⟩
  exact ⟨m, x, d.current_unique e (g _ (le_max_left _ _)) ▸ u, b, f⟩

end OrdinalRecursion.Splitting.LowPriority.Setup
