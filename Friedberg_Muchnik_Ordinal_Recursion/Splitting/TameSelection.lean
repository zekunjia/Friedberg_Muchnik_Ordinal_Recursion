module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TameStages
public import Friedberg_Muchnik_Ordinal_Recursion.NativeRun.Recursion

@[expose] public section

namespace OrdinalRecursion.Splitting.Tame

open Ordinal Order Eval High NativeRun

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β)
  {X : Obj β → Prop} {E F G : Obj β → Obj β → Prop} {L J s H q r : Obj β}

def Requests (E : Obj β → Obj β → Prop) (z : Obj β) :=
  ∃ i y, z = pair i y ∧ E i y

structure Schedule (X : Obj β → Prop) (E F G : Obj β → Obj β → Prop) : Prop where
  codes : ListsLevel (projectum β) E
  input : Stages X F
  requests : Stages (Requests E) G

theorem Schedule.bound (d : Schedule X E F G) (j : G s J) (m : Mem q J) :
    Cut (projectum β) (fst q) ∧ E (fst q) (snd q) := by
  obtain ⟨i, y, rfl, a⟩ := (d.requests.cover q).mpr ⟨_, _, j, m⟩
  rw [fst_pair, snd_pair]
  exact ⟨d.codes.domain _ _ a, a⟩

theorem Schedule.request_eq (d : Schedule X E F G) {t K : Obj β}
    (j : G s J) (m : Mem q J) (k : G t K) (n : Mem r K) (e : fst q = fst r) : q = r := by
  obtain ⟨i, y, rfl, a⟩ := (d.requests.cover q).mpr ⟨_, _, j, m⟩
  obtain ⟨u, z, rfl, b⟩ := (d.requests.cover r).mpr ⟨_, _, k, n⟩
  rw [fst_pair, fst_pair] at e
  subst u
  rw [d.codes.single _ _ _ a b]

def Eligible (s H L q : Obj β) : Prop :=
  (∀ t, Mem t s → ¬ RowAt H t q) ∧ ∃ x, Mem x L ∧ Mem x (fst (snd q))

def Select (s H L J q : Obj β) : Prop :=
  (Mem q J ∧ Eligible s H L q ∧ ∀ r, Mem r J → Eligible s H L r → ¬ Mem (fst r) (fst q)) ∨
  (q = (ops h).empty ∧ ∀ r, Mem r J → ¬ Eligible s H L r)

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {i j k l y : Γ → Obj β}

theorem bounded_eligible (a : Term v i) (b : Term v j) (c : Term v k) (e : Term v y) :
    Bounded Mem v (fun w => Eligible (i w) (j w) (k w) (y w)) :=
  .conj (.ball a (Bounded.rowAt b.lift .last e.lift).neg)
    (c.simple.bex ((simple_fst (simple_snd e.lift.simple)).mem_term .last))

theorem bounded_select (a : Term v i) (b : Term v j) (c : Term v k) (f : Term v l)
    (e : Term v y) : Bounded Mem v (fun w => Select h (i w) (j w) (k w) (l w) (y w)) := by
  have g := bounded_eligible a.lift b.lift c.lift .last
  have m := (simple_fst (Term.last (v := v)).simple).mem (simple_fst e.lift.simple)
  exact ((Bounded.mem e f).conj ((bounded_eligible a b c e).conj
    (.ball f (g.implies m.neg)))).disj ((Bounded.eq e (.param _)).conj (.ball f g.neg))

theorem Schedule.selects (d : Schedule X E F G) (j : G s J) (H L : Obj β) :
    ∃! q, Select h s H L J q := by
  by_cases any : ∃ q, Mem q J ∧ Eligible s H L q
  · obtain ⟨q, ⟨m, g⟩, first⟩ :=
      (InvImage.wf (fun r : Obj β => (fst r).val) ZFSet.mem_wf).has_min
        {r | Mem r J ∧ Eligible s H L r} any
    refine ⟨q, .inl ⟨m, g, fun r mr a => first r ⟨mr, a⟩⟩, ?_⟩
    rintro r (⟨n, b, least⟩ | ⟨_, bad⟩)
    · rcases compare (d.bound j n).1 (d.bound j m).1 with lt | eq | gt
      · exact (first r ⟨n, b⟩ lt).elim
      · exact d.request_eq j n j m eq
      · exact (least q m g gt).elim
    · exact (bad q m g).elim
  · refine ⟨_, .inr ⟨rfl, fun r m g => any ⟨r, m, g⟩⟩, ?_⟩
    exact fun r a => (a.resolve_left fun b => any ⟨r, b.1, b.2.1⟩).1

def Step (F G : Obj β → Obj β → Prop) (_ s H q : Obj β) :=
  ∃ L J, Fresh F s L ∧ G s J ∧ Select h s H L J q

theorem Schedule.step_native (d : Schedule X E F G) : Native4 Mem (Step h F G) := by
  have t (i : Fin 4) := (@Term.coord (Obj β) 4 i).lift.lift
  have l := (Term.last (v := coords (α := Obj β) 4)).lift
  exact (((d.input.fresh_native h).apply (t 1) l).conj
    ((d.requests.native.apply (t 1) .last).conj
      (.matrix (bounded_select h (t 1) (t 2) l .last (t 3))))).ex.ex

theorem Schedule.step_single (d : Schedule X E F G) : NativeRun.Single (Step h F G) := by
  rintro z s H v q r ⟨L, J, a, b, c⟩ ⟨M, K, u, t, w⟩
  obtain rfl := (d.input.fresh_total h _ v.2.1).unique a u
  obtain rfl := (d.requests.total _ v.2.1).unique b t
  exact (d.selects h b _ _).unique c w

theorem Schedule.step_total (d : Schedule X E F G) : NativeRun.Total (Step h F G) := by
  intro z s H v
  obtain ⟨L, a, _⟩ := d.input.fresh_total h _ v.2.1
  obtain ⟨J, b, _⟩ := d.requests.total _ v.2.1
  obtain ⟨q, c, _⟩ := d.selects h b H L
  exact ⟨q, _, _, a, b, c⟩

def Output (F G : Obj β → Obj β → Prop) :=
  Value (Step h F G) (ops h).empty

theorem Schedule.output_native (d : Schedule X E F G) : Native2 Mem (Output h F G) :=
  (value_native h (d.step_native h)).apply (.param _) (.coord 0) (.coord 1)

theorem Schedule.output_total (d : Schedule X E F G) : TotalOn (sigmaOneCof β) (Output h F G) :=
  values h (d.step_native h) (d.step_single h) (d.step_total h) _

def Act (F G : Obj β → Obj β → Prop) (s q : Obj β) :=
  Output h F G s q ∧ ∃ H L J, Valid (Step h F G) (ops h).empty s H ∧
    Fresh F s L ∧ G s J ∧ Mem q J ∧ Eligible s H L q

def Event (F G : Obj β → Obj β → Prop) (i s : Obj β) :=
  ∃ q, Act h F G s q ∧ i = fst q

theorem Schedule.event_native (d : Schedule X E F G) : Native2 Mem (Event h F G) := by
  have i := @Term.coord (Obj β) 2 0
  have s := @Term.coord (Obj β) 2 1
  let v₀ := coords (α := Obj β) 2
  have q := Term.last (v := v₀)
  have H := (Term.last (v := Bind v₀)).lift.lift
  have L := (Term.last (v := Bind (Bind v₀))).lift
  have t := s.lift.lift.lift.lift
  have y := q.lift.lift.lift
  have a := (valid_native h (d.step_native h)).apply (.param (ops h).empty) t H
  have f := (d.input.fresh_native h).apply t L
  have g := d.requests.native.apply t .last
  have b := (Bounded.mem y .last).conj (bounded_eligible t H L y)
  have p := a.conj (f.conj (g.conj (.matrix b)))
  exact ((((d.output_native h).apply s.lift q).conj p.ex.ex.ex).conj
    (.matrix (i.lift.simple.eq (simple_fst q.simple)))).ex

theorem Schedule.event_unique (d : Schedule X E F G) (i s t : Obj β)
    (a : Event h F G i s) (b : Event h F G i t) : s = t := by
  obtain ⟨q, ⟨u, H, L, J, v, _, j, m, f⟩, rfl⟩ := a
  obtain ⟨r, ⟨w, K, M, I, z, _, k, n, g⟩, e⟩ := b
  obtain rfl := d.request_eq j m k n e
  rcases compare v.2.1 z.2.1 with lt | eq | gt
  · exact (g.1 _ lt ((z.exact (d.step_single h) _).mpr ⟨_, lt, _, u, rfl⟩)).elim
  · exact eq
  · exact (f.1 _ gt ((v.exact (d.step_single h) _).mpr ⟨_, gt, _, w, rfl⟩)).elim

theorem Schedule.selected (d : Schedule X E F G) (j : G s J) (f : Fresh F s L)
    (m : Mem q J) (meet : ∃ x, Mem x L ∧ Mem x (fst (snd q)))
    (unused : ∀ t, Mem t s → ¬ Output h F G t q) :
    Output h F G s q ∨ ∃ i, Mem i (fst q) ∧ Event h F G i s := by
  have cut := d.requests.domain _ _ j
  obtain ⟨r, out, _⟩ := d.output_total h s cut
  obtain ⟨H, v, L', J', a, b, z⟩ := out
  obtain rfl := (d.input.fresh_total h _ cut).unique f a
  obtain rfl := (d.requests.total _ cut).unique j b
  have eligible : Eligible s H L q := ⟨fun t mt u => unused t mt (v.at u), meet⟩
  obtain ⟨n, p, l⟩ := z.resolve_right (fun b => b.2 _ m eligible)
  have u : Output h F G s r := ⟨H, v, L, J, f, j, .inl ⟨n, p, l⟩⟩
  rcases compare (d.bound j n).1 (d.bound j m).1 with lt | eq | gt
  · exact .inr ⟨_, lt, r, ⟨u, H, L, J, v, f, j, n, p⟩, rfl⟩
  · exact .inl (d.request_eq j n j m eq ▸ u)
  · exact (l q m eligible gt).elim

end OrdinalRecursion.Splitting.Tame
