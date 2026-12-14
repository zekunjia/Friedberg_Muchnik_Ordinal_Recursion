module

public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.Second
public import Friedberg_Muchnik_Ordinal_Recursion.Definability.NormalForm
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.Exhaustion

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet

universe u
variable {β δ μ : Ordinal.{u}} {P : Obj β → Obj β → Prop}
  {f : Ordinal.{u} → Ordinal.{u}}

theorem graph_of_total (h : IsSuccLimit β) (b : δ ≤ β) (m : μ ≤ β)
    (dom : ∀ x y, P x y → Cut δ x) (cod : ∀ x y, P x y → Cut μ y)
    (t : TotalOn δ P) :
    ∃ f, (∀ i < δ, f i < μ) ∧ P = Graph δ f := by
  have val (i : Ordinal.{u}) (hi : i < δ) :
      ∃ j : Ordinal.{u}, ∃ hj : j < μ, P (point h (hi.trans_le b)) (point h (hj.trans_le m)) := by
    obtain ⟨x, hx, _⟩ := t _ ((cut_point h (hi.trans_le b)).2 hi)
    obtain ⟨j, hj, rfl⟩ := (cut_iff h m x).1 (cod _ _ hx)
    exact ⟨j, hj, hx⟩
  let f := fun i : Ordinal.{u} => if hi : i < δ then (val i hi).choose else 0
  have spec (i) (hi : i < δ) :
      ∃ hj : f i < μ, P (point h (hi.trans_le b)) (point h (hj.trans_le m)) := by
    unfold f
    simp only [dite_eq_left hi]
    exact (val i hi).choose_spec
  refine ⟨f, fun i hi => (spec i hi).choose, ?_⟩
  funext x y
  apply propext
  constructor
  · intro p
    obtain ⟨i, hi, rfl⟩ := (cut_iff h b x).1 (dom _ _ p)
    obtain ⟨j, s⟩ := spec i hi
    exact ⟨i, hi, rfl, congrArg Subtype.val ((t _ ((cut_point h _).2 hi)).unique s p)⟩
  · rintro ⟨i, hi, e, g⟩
    obtain ⟨j, s⟩ := spec i hi
    have xeq : x = point h (hi.trans_le b) := Subtype.ext e.symm
    have yeq : y = point h (j.trans_le m) := Subtype.ext g.symm
    rwa [xeq, yeq]

theorem short_cut (h : IsSuccLimit β) (hd : δ < kappa β) : δ < projectum β :=
  hd.trans_le (kappa_spec h).1

theorem short_negative (h : IsSuccLimit β) (l : CofBelow β) (hd : δ < kappa β)
    (dom : ∀ x y, P x y → Cut δ x) (cod : ∀ x y, P x y → Cut (projectum β) y)
    (t : TotalOn δ P) (neg : Native2 Mem (fun x y => ¬ P x y)) :
    Native2 Mem P := by
  have d := short_cut h hd
  obtain ⟨f, map, rfl⟩ := graph_of_total h (d.le.trans (projectum_le h)) (projectum_le h) dom cod t
  have g : StrictGraph (@Mem β) (Graph δ f) :=
    (SigmaTwo.rejection neg).congr fun _ => not_not
  have a : StrictMap β δ (projectum β) f := ⟨d.le.trans (projectum_le h), projectum_le h, map, g⟩
  obtain ⟨j, hj, b⟩ := a.bounded h hd
  have v := @Term.coord (Obj β) 2
  have err := (l.ordinal_trace h).bounded_binary h d hj neg (v 0) (v 1)
  have dx := Bounded.cut h a.dom (v 0)
  have dy := Bounded.cut h (hj.le.trans (projectum_le h)) (v 1)
  refine .matrix ((dx.conj (dy.conj err.neg)).congr ?_)
  intro w
  constructor
  · rintro ⟨x, y, bad⟩
    exact Classical.byContradiction fun no => bad ⟨x, y, no⟩
  · intro p
    refine ⟨dom _ _ p, ?_, fun q => q.2.2 p⟩
    obtain ⟨i, hi, _, eq⟩ := p
    exact mem_toZFSet_iff.2 ⟨_, b i hi, eq⟩

theorem NativeMap.internal_short (h : IsSuccLimit β) (l : CofBelow β) (hd : δ < kappa β)
    (n : NativeMap β δ (projectum β) f) : InternalMap β δ (projectum β) f := by
  obtain ⟨j, hj, bd⟩ := n.toStrict.bounded h hd
  have m : NativeMap β δ j f := ⟨n.dom, hj.le.trans n.cod, bd, n.native⟩
  have a := m.internal_of_trace h (l.ordinal_trace h) (short_cut h hd) hj
  exact ⟨a.dom, l.proper h, n.maps, a.graph⟩

def HeadOf (E : Obj β → Obj β → Prop) (i x : Obj β) : Prop :=
  ∃ z t, E i z ∧ z = Eval.pair x t

theorem Native2.head {E : Obj β → Obj β → Prop} (n : Native2 Mem E) :
    Native2 Mem (HeadOf E) := by
  have i := @Term.coord (Obj β) 2 0
  have x := @Term.coord (Obj β) 2 1
  have z := Term.last (v := coords (α := Obj β) 2)
  have q := z.lift.simple.eq (Eval.simple_pair x.lift.lift.simple Term.last.simple)
  exact ((n.apply i.lift.lift z.lift).conj (.matrix q)).ex.ex

theorem Native2.chain {G : Obj β → Obj β → Prop} (n : Native2 Mem P) (m : Native2 Mem G) :
    Native2 Mem (fun x z => ∃ y, P x y ∧ G y z) :=
  ((n.apply (Term.coord (0 : Fin 2)).lift .last).conj
    (m.apply .last (Term.coord (1 : Fin 2)).lift)).ex

theorem StrictGraph.leading (h : IsSuccLimit β) (hp : StrictGraph Mem P) :
    ∃ R : Obj β → Obj β → Prop, Native2 Mem R ∧
      (∀ x, (∃ y, P x y) → ∃ w, ¬ R x w) ∧
      ∀ x w, ¬ R x w → ∃ y z, w = Eval.pair y z ∧ P x y := by
  obtain ⟨Q, n, eq⟩ := hp.rejection h
  let R := fun x w => ¬ ∃ y z, Eval.pair y z = w ∧ ¬ Q x y z
  have a := @Term.coord (Obj β) 1 0
  have y := Term.last (v := coords (α := Obj β) 1)
  have test := (n.apply a.lift.lift y.lift .last).pair_rejection h
  have nr : Native2 Mem R := by
    refine test.subst (f := fun w : Fin 2 → Obj β => (![w 0], w 1)) ?_
    intro _ ht
    cases ht with
    | last => exact .coord 1
    | prev h =>
      obtain ⟨i, rfl⟩ := h
      have eq : i = 0 := Subsingleton.elim _ _
      subst i
      exact .coord 0
  refine ⟨R, nr, ?_, ?_⟩
  · rintro x ⟨y, p⟩
    obtain ⟨z, nz⟩ := (eq x y).mp p
    exact ⟨Eval.pair y z, not_not.2 ⟨y, z, rfl, nz⟩⟩
  · intro x w nw
    obtain ⟨y, z, e, b⟩ := not_not.1 nw
    exact ⟨y, z, e.symm, (eq _ _).2 ⟨z, b⟩⟩

end OrdinalRecursion
