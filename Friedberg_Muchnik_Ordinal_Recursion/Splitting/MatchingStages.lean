module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Cover
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PairChoice
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TameSelection

@[expose] public section

namespace OrdinalRecursion.Splitting.Matched

open Ordinal Order Eval High NativeRun Greedy Tame

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  {X : Obj β → Prop} {E F G : Obj β → Obj β → Prop} {j : Obj β → Obj β}
  {L J s H q r M A z : Obj β}

def Tagged (X : Obj β → Prop) (j : Obj β → Obj β) (z : Obj β) :=
  ∃ x, X x ∧ z = pair (j x) x

structure Data (X : Obj β → Prop) (j : Obj β → Obj β)
    (E F G : Obj β → Obj β → Prop) : Prop extends Schedule (Tagged X j) E F G where
  injection : Function.Injective j
  graph : Native2 Mem (fun x y => j x = y)
  cut : ∀ x, Cut (projectum β) (j x)

include h in
theorem data (a : Native1 Mem X) : ∃ j E F G, Data X j E F G := by
  obtain ⟨j, n, inj, c⟩ := projectum_embedding h
  have m : Native1 Mem (Tagged X j) := by
    have x := Term.last (v := coords (α := Obj β) 1)
    have e := (Term.coord 0).lift.lift.simple.eq (simple_pair Term.last.simple x.lift.simple)
    refine ((a.apply x).conj (((n.apply x.lift .last).conj (.matrix e)).ex)).ex.congr ?_
    intro w
    exact ⟨fun ⟨y, b, z, e, t⟩ => ⟨y, b, by change j y = z at e; subst z; exact t⟩, fun ⟨y, b, t⟩ => ⟨y, b, j y, rfl, t⟩⟩
  obtain ⟨E, ne, e⟩ := names h
  obtain ⟨F, f⟩ := stages h m
  obtain ⟨G, g⟩ := stages h ne.pack_pairs
  exact ⟨_, _, _, _, ⟨e, f, g⟩, inj, n, c⟩

theorem Data.fresh (d : Data X j E F G) (f : Fresh F s L) (m : Mem z L) :
    X (snd z) ∧ fst z = j (snd z) ∧ z = pair (fst z) (snd z) := by
  obtain ⟨x, a, rfl⟩ := (d.input.cover z).mpr ⟨s, ((d.input.fresh_iff f).mp m).1⟩
  rw [fst_pair, snd_pair]
  exact ⟨a, rfl, rfl⟩

def Used (H k : Obj β) : Prop :=
  ∃ w, Mem w H ∧ ∃ e, Mem e (snd w) ∧ fst e = k

def Edge (H L J e : Obj β) : Prop :=
  ∃ q, Mem q J ∧ ¬ Used H (fst q) ∧
    ∃ z, Mem z L ∧ Mem (snd z) (fst (snd q)) ∧ e = pair (fst q) (fst z)

noncomputable def square := productObj (point h (proper h l)) (point h (proper h l))

def GraphOf (H L J A : Obj β) : Prop :=
  ∀ e, Mem e A ↔ Mem e (square h l) ∧ Edge H L J e

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {u₁ u₂ u₃ u₄ : Γ → Obj β}

theorem bounded_used (a : Term v u₁) (b : Simple v u₂) :
    Bounded Mem v (fun w => Used (u₁ w) (u₂ w)) :=
  a.simple.bex ((simple_snd (Term.last (v := v)).simple).bex
    ((simple_fst Term.last.simple).eq b.lift.lift))

theorem bounded_edge (a : Term v u₁) (b : Term v u₂) (c : Term v u₃) (e : Term v u₄) :
    Bounded Mem v (fun w => Edge (u₁ w) (u₂ w) (u₃ w) (u₄ w)) := by
  have q := (Term.last (v := v)).simple
  have z := (Term.last (v := Bind v)).simple
  have p := (simple_snd z).mem (simple_fst (simple_snd q.lift))
  have m := e.lift.lift.simple.eq (simple_pair (simple_fst q.lift) (simple_fst z))
  exact c.simple.bex ((bounded_used a.lift (simple_fst q)).neg.conj (b.lift.simple.bex (p.conj m)))

theorem bounded_graph (a : Term v u₁) (b : Term v u₂) (c : Term v u₃) (e : Term v u₄) :
    Bounded Mem v (fun w => GraphOf h l (u₁ w) (u₂ w) (u₃ w) (u₄ w)) := by
  have q := bounded_edge a.lift b.lift c.lift .last
  have p := e.simple.ball ((Bounded.mem .last (.param (square h l))).conj q)
  have t := (Term.param (square h l)).simple.ball (q.implies (.mem .last e.lift))
  exact (p.conj t).congr fun _ => ⟨fun ⟨u, v⟩ x => ⟨u x, fun ⟨m, f⟩ => v x m f⟩,
    fun u => ⟨fun x => (u x).mp, fun x m f => (u x).mpr ⟨m, f⟩⟩⟩

theorem GraphOf.edges (g : GraphOf h l H L J A) : Edges A :=
  fun _ m => ((g (objOfMem (y := A) m)).mp m).1

def Update (F G : Obj β → Obj β → Prop) (_ s H M : Obj β) :=
  ∃ L J A R, Fresh F s L ∧ G s J ∧ GraphOf h l H L J A ∧ Choice h l A R M

theorem Data.native (d : Data X j E F G) : Native4 Mem (Update h l F G) := by
  let v := coords (α := Obj β) 4
  have t (i : Fin 4) := (@Term.coord (Obj β) 4 i).lift.lift.lift.lift
  have b := (Term.last (v := v)).lift.lift.lift
  have c := (Term.last (v := Bind v)).lift.lift
  have a := (Term.last (v := Bind (Bind v))).lift
  have p := (bounded_graph h l (t 2) b c a).conj (bounded_choice h l a .last (t 3))
  exact (((d.input.fresh_native h).apply (t 1) b).conj
    ((d.requests.native.apply (t 1) c).conj (.matrix p))).ex.ex.ex.ex

theorem Data.single (d : Data X j E F G) : NativeRun.Single (Update h l F G) := by
  rintro z s H v q r ⟨L, J, A, B, a, b, c, m⟩ ⟨K, I, W, Z, u, t, w, n⟩
  obtain rfl := (d.input.fresh_total h _ v.2.1).unique a u
  obtain rfl := (d.requests.total _ v.2.1).unique b t
  obtain rfl : A = W := obj_ext (fun x => (c x).trans (w x).symm)
  exact (m.unique h l n).2

theorem Data.total (d : Data X j E F G) : NativeRun.Total (Update h l F G) := by
  intro z s H v
  obtain ⟨L, a, _⟩ := d.input.fresh_total h _ v.2.1
  obtain ⟨J, b, _⟩ := d.requests.total _ v.2.1
  obtain ⟨A, g⟩ := Bounded.separate (p := Edge H L J)
    (bounded_edge (.param _) (.param _) (.param _) (.coord 0)) (square h l)
  obtain ⟨R, M, m⟩ := choice h l A
  exact ⟨M, _, _, _, R, a, b, g, m⟩

def Chosen (F G : Obj β → Obj β → Prop) :=
  Value (Update h l F G) (ops h).empty

theorem Data.chosen_native (d : Data X j E F G) : Native2 Mem (Chosen h l F G) :=
  (value_native h (d.native h l)).apply (.param _) (.coord 0) (.coord 1)

theorem Data.chosen_total (d : Data X j E F G) :
    TotalOn (sigmaOneCof β) (Chosen h l F G) :=
  values h (d.native h l) (d.single h l) (d.total h l) _

end OrdinalRecursion.Splitting.Matched
