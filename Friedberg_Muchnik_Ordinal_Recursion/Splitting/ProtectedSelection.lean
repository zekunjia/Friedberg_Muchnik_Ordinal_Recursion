module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Reservations

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Reservations

open Eval High NativeRun Tame

variable {X : Obj β → Prop} {E F G : Obj β → Obj β → Prop} {L J s H q r B C : Obj β}
  {D : Bool → Obj β → Obj β → Prop} {V : Bool → Obj β → Obj β} (h : IsSuccLimit β)

structure Data (X : Obj β → Prop) (V : Bool → Obj β → Obj β) (E F G : Obj β → Obj β → Prop)
    (D : Bool → Obj β → Obj β → Prop) : Prop extends Schedule X E F G where
  records : ∀ i, Display (V i) (D i)
  apart : SeparatedOn X (V false) (V true)

def Covers (x y : Obj β) :=
  Cut (projectum β) (fst y) ∧ y = pair (fst y) (snd y) ∧ Mem x (snd y)

def Guard (B x r : Obj β) :=
  ∃ y, Mem y B ∧ Covers x y ∧ ¬ Mem r (fst y)

def Free (B C x r : Obj β) := ¬ Guard B x r ∧ ¬ Guard C x r

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {i j k l y x b c : Γ → Obj β}

include h in
theorem bounded_covers (a : Term v x) (u : Term v y) :
    Bounded Mem v (fun w => Covers (x w) (y w)) := by
  have m := simple_fst u.simple
  have n := simple_snd u.simple
  have t : Bounded Mem v (fun w => Cut (projectum β) (fst (y w))) := by
    have r : Matrix3 (fun i _ _ => Cut (projectum β) i) :=
      Bounded.cut h (projectum_le h) (.coord 0)
    exact simple_matrix r m m m
  exact t.conj ((u.simple.eq (simple_pair m n)).conj (n.mem_term a))

include h in
theorem bounded_guard (t : Term v b) (a : Term v x) (u : Simple v y) :
    Bounded Mem v (fun w => Guard (b w) (x w) (y w)) :=
  t.simple.bex ((bounded_covers h a.lift .last).conj
    (u.lift.mem (simple_fst Term.last.simple)).neg)

def Eligible (s H L B C q : Obj β) : Prop :=
  (∀ t, Mem t s → ¬ RowAt H t q) ∧ ∃ x, Mem x L ∧ Mem x (fst (snd q)) ∧ Free B C x (fst q)

def Select (s H L J B C q : Obj β) : Prop :=
  (Mem q J ∧ Eligible s H L B C q ∧ ∀ r, Mem r J → Eligible s H L B C r → ¬ Mem (fst r) (fst q)) ∨
  (q = (ops h).empty ∧ ∀ r, Mem r J → ¬ Eligible s H L B C r)

include h in
theorem bounded_eligible (a : Term v i) (h₁ : Term v j) (h₂ : Term v k) (u : Term v b) (w : Term v c) (e : Term v y) :
    Bounded Mem v (fun w => Eligible (i w) (j w) (k w) (b w) (c w) (y w)) :=
  .conj (.ball a (Bounded.rowAt h₁.lift .last e.lift).neg)
    (h₂.simple.bex (((simple_fst (simple_snd e.lift.simple)).mem_term .last).conj
      ((bounded_guard h u.lift .last (simple_fst e.lift.simple)).neg.conj
        (bounded_guard h w.lift .last (simple_fst e.lift.simple)).neg)))

theorem bounded_select (a : Term v i) (h₁ : Term v j) (h₂ : Term v k) (f : Term v l)
    (u : Term v b) (w : Term v c) (e : Term v y) : Bounded Mem v (fun w => Select h (i w) (j w) (k w) (l w) (b w) (c w) (y w)) := by
  have g := bounded_eligible h a.lift h₁.lift h₂.lift u.lift w.lift .last
  have m := (simple_fst (Term.last (v := v)).simple).mem (simple_fst e.lift.simple)
  exact ((Bounded.mem e f).conj ((bounded_eligible h a h₁ h₂ u w e).conj
    (.ball f (g.implies m.neg)))).disj ((Bounded.eq e (.param _)).conj (.ball f g.neg))

theorem selects (d : Schedule X E F G) (j : G s J) (H L B C : Obj β) :
    ∃! q, Select h s H L J B C q := by
  by_cases any : ∃ q, Mem q J ∧ Eligible s H L B C q
  · obtain ⟨q, ⟨m, g⟩, first⟩ :=
      (InvImage.wf (fun r : Obj β => (fst r).val) ZFSet.mem_wf).has_min
        {r | Mem r J ∧ Eligible s H L B C r} any
    refine ⟨q, .inl ⟨m, g, fun r mr a => first r ⟨mr, a⟩⟩, ?_⟩
    rintro r (⟨n, b, least⟩ | ⟨_, bad⟩)
    · rcases compare (d.bound j n).1 (d.bound j m).1 with lt | eq | gt
      · exact (first r ⟨n, b⟩ lt).elim
      · exact d.request_eq j n j m eq
      · exact (least q m g gt).elim
    · exact (bad q m g).elim
  · refine ⟨_, .inr ⟨rfl, fun r m g => any ⟨r, m, g⟩⟩, ?_⟩
    exact fun r a => (a.resolve_left fun b => any ⟨r, b.1, b.2.1⟩).1

def Step (F G : Obj β → Obj β → Prop) (D : Bool → Obj β → Obj β → Prop)
    (_ s H q : Obj β) :=
  ∃ L J B C, Fresh F s L ∧ G s J ∧ D false s B ∧ D true s C ∧ Select h s H L J B C q

variable (d : Data X V E F G D)
include d

theorem Data.step_native : Native4 Mem (Step h F G D) := by
  let v := coords (α := Obj β) 4
  have t (i : Fin 4) := (@Term.coord (Obj β) 4 i).lift.lift.lift.lift
  have l := (Term.last (v := v)).lift.lift.lift
  have j := (Term.last (v := Bind v)).lift.lift
  have b := (Term.last (v := Bind (Bind v))).lift
  have sel := bounded_select h (t 1) (t 2) l j b .last (t 3)
  have recs := ((d.records false).native.apply (t 1) b).conj
    (((d.records true).native.apply (t 1) .last).conj (.matrix sel))
  exact (((d.input.fresh_native h).apply (t 1) l).conj
    ((d.requests.native.apply (t 1) j).conj recs)).ex.ex.ex.ex

theorem Data.step_single : NativeRun.Single (Step h F G D) := by
  rintro z s H v q r ⟨L, J, B, C, a, b, i, k, c⟩ ⟨M, K, R, S, u, t, x, y, w⟩
  obtain rfl := (d.input.fresh_total h _ v.2.1).unique a u
  obtain rfl := (d.requests.total _ v.2.1).unique b t
  obtain rfl := ((d.records false).total _ v.2.1).unique i x
  obtain rfl := ((d.records true).total _ v.2.1).unique k y
  exact (selects h d.toSchedule b _ _ _ _).unique c w

theorem Data.step_total : NativeRun.Total (Step h F G D) := by
  intro z s H v
  obtain ⟨L, a, _⟩ := d.input.fresh_total h _ v.2.1
  obtain ⟨J, b, _⟩ := d.requests.total _ v.2.1
  obtain ⟨B, u, _⟩ := (d.records false).total _ v.2.1
  obtain ⟨C, w, _⟩ := (d.records true).total _ v.2.1
  obtain ⟨q, c, _⟩ := selects h d.toSchedule b H L B C
  exact ⟨q, _, _, _, _, a, b, u, w, c⟩

def Output (F G : Obj β → Obj β → Prop) (D : Bool → Obj β → Obj β → Prop) :=
  Value (Step h F G D) (ops h).empty

theorem Data.output_native : Native2 Mem (Output h F G D) :=
  (value_native h (d.step_native h)).apply (.param _) (.coord 0) (.coord 1)

theorem Data.output_total : TotalOn (sigmaOneCof β) (Output h F G D) :=
  values h (d.step_native h) (d.step_single h) (d.step_total h) _

def Event (F G : Obj β → Obj β → Prop) (D : Bool → Obj β → Obj β → Prop) (i s : Obj β) :=
  ∃ q, Output h F G D s q ∧ q ≠ (ops h).empty ∧ i = fst q

theorem Data.event_native : Native2 Mem (Event h F G D) := by
  have i := @Term.coord (Obj β) 2 0
  have q := Term.last (v := coords (α := Obj β) 2)
  exact (((d.output_native h).apply (Term.coord 1).lift q).conj
    (.matrix ((Bounded.eq q (.param _)).neg.conj (i.lift.simple.eq (simple_fst q.simple))))).ex

theorem Data.event_unique (i s t : Obj β)
    (a : Event h F G D i s) (b : Event h F G D i t) : s = t := by
  obtain ⟨q, u, c, rfl⟩ := a
  obtain ⟨r, w, p, e⟩ := b
  have u' := u
  have w' := w
  obtain ⟨H, v, L, J, _, _, _, j, _, _, sel⟩ := u
  obtain ⟨K, z, M, I, _, _, _, k, _, _, act⟩ := w
  obtain ⟨m, f, _⟩ := sel.resolve_right fun t => c t.1
  obtain ⟨n, g, _⟩ := act.resolve_right fun t => p t.1
  obtain rfl := d.request_eq j m k n e
  rcases compare v.2.1 z.2.1 with lt | eq | gt
  · exact (g.1 _ lt ((z.exact (d.step_single h) _).mpr ⟨_, lt, _, u', rfl⟩)).elim
  · exact eq
  · exact (f.1 _ gt ((v.exact (d.step_single h) _).mpr ⟨_, gt, _, w', rfl⟩)).elim

theorem Data.quiet (pc : projectum β ≤ sigmaOneCof β) {k : Obj β} (c : Cut (projectum β) k) :
    Eventually fun t => ∀ q, Output h F G D t q → q ≠ (ops h).empty → ¬ Mem (fst q) k := by
  obtain ⟨δ, u, rfl⟩ := (cut_iff h (projectum_le h) k).mp c
  obtain ⟨s, y, bound⟩ := bound_stages h u (u.trans_le pc)
    (d.event_native h) (d.event_unique h)
  refine ⟨s, y, fun t ct l q out z m => ?_⟩
  have back := bound (fst q) t m ct ⟨q, out, z, rfl⟩
  exact ZFSet.mem_irrefl t.val (((ZFSet.isOrdinal_toZFSet _).mem ct).isTransitive.mem_trans back l)

theorem Data.selected (j : G s J) (f : Fresh F s L) (b : D false s B) (c : D true s C)
    (m : Mem q J) (out : Output h F G D s r)
    (meet : ∃ x, Mem x L ∧ Mem x (fst (snd q)) ∧ Free B C x (fst q))
    (unused : ∀ t, ¬ Output h F G D t q) :
    r ≠ (ops h).empty ∧ Mem (fst r) (fst q) := by
  have cut := d.requests.domain _ _ j
  have original := out
  obtain ⟨H, v, L', J', B', C', a, u, e, y, z⟩ := out
  obtain rfl := (d.input.fresh_total h _ cut).unique f a
  obtain rfl := (d.requests.total _ cut).unique j u
  obtain rfl := ((d.records false).total _ cut).unique b e
  obtain rfl := ((d.records true).total _ cut).unique c y
  have eligible : Eligible s H L B C q := ⟨fun t _ w => unused t (v.at w), meet⟩
  obtain ⟨n, _, l⟩ := z.resolve_right (fun u => u.2 _ m eligible)
  have nonempty : r ≠ (ops h).empty := by
    obtain ⟨k, x, eq, _⟩ := (d.requests.cover r).mpr ⟨s, J, j, n⟩
    rw [eq]
    intro eq
    have a : Mem ((ops h).singleton k) (pair k x) := ZFSet.mem_pair.mpr (.inl rfl)
    exact (ops h).empty_spec _ (eq ▸ a)
  rcases compare (d.bound j n).1 (d.bound j m).1 with lt | eq | gt
  · exact ⟨nonempty, lt⟩
  · exact (unused s (d.request_eq j n j m eq ▸ original)).elim
  · exact (l q m eligible gt).elim

end Reservations
end OrdinalRecursion.Splitting
