module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ExclusionState
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Decide

namespace OrdinalRecursion.Splitting.Friedman.Visit

@[expose] public section

open Ordinal Order High Coding

universe u

open Decision

namespace Data

variable {Γ : Type (u + 1)} {σ : Scope Γ (Obj height.{u})} {Z : Γ → Data.{u}}
  {A G X R V T U : Γ → Obj height} {d : Data.{u}} {a r t x y z H : Obj height.{u}}

def Reserves (Δ n r t W : Obj height.{u}) :=
  ∀ y, Mem y W → (Mem (fst y) Δ → Mem (snd y) n) ∧ (fst y = r → Mem (snd y) t)

def Arm (d : Data.{u}) (i : Bool) (a G r τ U : Obj height) :=
  ∃ W, Mem W (candidates dependencies a (predictionAt a) (d.bans a G) d.N) ∧
  ∃ U', Mem U' (alphabet d.N) ∧ ∃ Q, Mem Q (alphabet d.N) ∧ ∃ z, Mem z d.N ∧
    Included U U' ∧ Mem (Eval.quintuple a U' Q Q z) (d.eval (.factor i)) ∧
      Included Q W ∧ Reserves (d.delta a G) d.n r τ W

def Seek (d : Data.{u}) (a G r τ : Obj height) :=
  ∃ U, Mem U (alphabet d.N) ∧ ∃ V, Mem V (alphabet d.N) ∧ ∃ z, Mem z d.N ∧
    Mem (Eval.quintuple a (wholeRow r) U V z) (d.eval .source) ∧
      d.Arm false a G r τ U ∧ d.Arm true a G r τ V

def Admissible (d : Data.{u}) (a G r τ : Obj height) :=
  Probe r a ∧ d.EligibleNow G r ∧ ¬Mem τ d.n ∧ d.Seek a G r τ

def Possible (d : Data.{u}) (a G y : Obj height) :=
  d.Ready a ∧ ∃ r, Mem r d.N ∧ ∃ τ, Mem τ time ∧ y = code r τ ∧ d.Admissible a G r τ

def Choose (d : Data.{u}) (a G : Obj height) := Long.First d.span (d.Possible a G)

theorem reserved_test (w : Simple σ X) (δ : Simple σ V) (n : Simple σ U)
    (r : Simple σ R) (t : Simple σ T) :
    Bounded Mem σ (fun z => Reserves (V z) (U z) (R z) (T z) (X z)) := by
  have v := simple_fst (Term.last (v := σ)).simple
  have i := simple_snd (Term.last (v := σ)).simple
  exact w.ball (((v.mem δ.lift).implies (i.mem n.lift)).conj
    ((v.eq r.lift).implies (i.mem t.lift)))

theorem simple_choices {P : Γ → Obj height.{u}} (a : Simple σ A) (p : Simple σ P)
    (n : Simple σ R) :
    Simple σ (fun z => candidates dependencies (A z) (predictionAt (A z)) (P z) (R z)) := by
  have v := (Term.last (v := Bind σ)).simple
  have w := Term.last (v := σ)
  have t := (v.mem p.lift.lift).neg.conj
    ((v.mem (Long.simple_product a.lift.lift (Term.param time).simple)).implies
      (v.mem (simple_predictionAt a.lift.lift)))
  exact Long.simple_select limit (P := fun z =>
    Eligible dependencies (A z) (predictionAt (A z)) (P z)) (simple_alphabet n)
    ((bounded_closed w).conj (.ball w t))

theorem SimpleData.arm (s : SimpleData σ Z) (i : Bool) (a : Simple σ A) (g : Simple σ G)
    (r : Simple σ R) (t : Simple σ T) (u : Simple σ U) :
    Bounded Mem σ (fun z => (Z z).Arm i (A z) (G z) (R z) (T z) (U z)) := by
  have W := (Term.last (v := σ)).lift.lift.lift.simple
  have D := (Term.last (v := Bind σ)).lift.lift.simple
  have Q := (Term.last (v := Bind (Bind σ))).lift.simple
  have good := reserved_test W (s.delta a g).lift.lift.lift.lift s.n.lift.lift.lift.lift
    r.lift.lift.lift.lift t.lift.lift.lift.lift
  have test := (Eval.simple_quintuple a.lift.lift.lift.lift D Q Q Term.last.simple).mem
    (s.eval (.factor i)).lift.lift.lift.lift
  have h := (bounded_included u.lift.lift.lift.lift D).conj (test.conj
    ((bounded_included Q W).conj good))
  have b := simple_alphabet s.N
  exact (simple_choices a (s.bans a g) s.N).bex
    (b.lift.bex (b.lift.lift.bex (s.N.lift.lift.lift.bex h)))

theorem SimpleData.seek (s : SimpleData σ Z) (a : Simple σ A) (g : Simple σ G)
    (r : Simple σ R) (t : Simple σ T) :
    Bounded Mem σ (fun z => (Z z).Seek (A z) (G z) (R z) (T z)) := by
  have U := (Term.last (v := σ)).lift.lift.simple
  have V := (Term.last (v := Bind σ)).lift.simple
  have q := s.lift.lift.lift
  have m := (Eval.simple_quintuple a.lift.lift.lift (simple_wholeRow r.lift.lift.lift)
    U V Term.last.simple).mem (q.eval .source)
  have l := q.arm false a.lift.lift.lift g.lift.lift.lift r.lift.lift.lift t.lift.lift.lift U
  have p := q.arm true a.lift.lift.lift g.lift.lift.lift r.lift.lift.lift t.lift.lift.lift V
  have b := simple_alphabet s.N
  exact b.bex (b.lift.bex (s.N.lift.lift.bex (m.conj (l.conj p))))

theorem SimpleData.admissible (s : SimpleData σ Z) (a : Simple σ A) (g : Simple σ G)
    (r : Simple σ R) (t : Simple σ T) :
    Bounded Mem σ (fun z => (Z z).Admissible (A z) (G z) (R z) (T z)) :=
  (bounded_probe r a).conj ((s.eligible g r).conj
    ((t.mem s.n).neg.conj (s.seek a g r t)))

theorem SimpleData.possible (s : SimpleData σ Z) (a : Simple σ A) (g : Simple σ G)
    (x : Simple σ X) : Bounded Mem σ (fun z => (Z z).Possible (A z) (G z) (X z)) := by
  have r := (Term.last (v := σ)).lift.simple
  have k := Long.simple_packOrd limit cof_below r Term.last.simple
  exact (s.ready a).conj (s.N.bex ((Term.param time).simple.bex
    ((x.lift.lift.eq k).conj (s.lift.lift.admissible a.lift.lift g.lift.lift r Term.last.simple))))

theorem SimpleData.choose (s : SimpleData σ Z) (a : Simple σ A) (g : Simple σ G)
    (x : Simple σ X) : Bounded Mem σ (fun z => (Z z).Choose (A z) (G z) (X z)) :=
  Long.first_bounded (P := fun z => (Z z).Possible (A z) (G z)) s.span x (s.possible a g x)
    (s.lift.possible a.lift g.lift Term.last.simple)

noncomputable def orders (d : Data.{u}) := Long.solve limit cof_below d.span d.Choose
noncomputable def result (d : Data.{u}) := d.bans d.N d.orders
noncomputable def raised (d : Data.{u}) := Long.select limit d.N (d.Active d.orders)

theorem SimpleData.orders (s : SimpleData σ Z) : Simple σ (fun z => (Z z).orders) := by
  have G := (Term.last (v := σ)).lift.lift.simple
  have a := (Term.last (v := Bind σ)).lift.simple
  exact Long.simple_solve limit cof_below (A := fun z => (Z z).Choose) s.span
    (s.lift.lift.lift.choose a (Decision.simple_cut a G) Term.last.simple)

theorem SimpleData.result (s : SimpleData σ Z) : Simple σ (fun z => (Z z).result) :=
  s.bans s.N s.orders

theorem SimpleData.raised (s : SimpleData σ Z) : Simple σ (fun z => (Z z).raised) :=
  Long.simple_select limit (P := fun z => (Z z).Active (Z z).orders) s.N
    (s.lift.active s.orders.lift Term.last.simple)

theorem mem_raised : Mem a d.raised ↔ Mem a d.N ∧ d.Active d.orders a :=
  Long.mem_select limit _ ((constant d).active (Term.param _).simple (Term.coord 0).simple)

end Data

end
end OrdinalRecursion.Splitting.Friedman.Visit
