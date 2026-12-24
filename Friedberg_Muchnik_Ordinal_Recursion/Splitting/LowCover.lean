module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowInjection
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowWitness

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Eval High Matched Tame

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  {A : Obj β → Prop} {P U L W S t x z : Obj β}

/-- Each point of A may be given color i if it is in O i, or either color if in R.
All stages use the same labels in the projectum. -/
structure LowCover (A : Obj β → Prop) where
  O : Bool → Obj β → Prop
  R : Obj β → Prop
  j : Obj β → Obj β
  T : Obj β → Obj β → Prop
  V : Bool → Obj β → Obj β → Prop
  native : Native1 Mem A
  permitted : ∀ i, Native1 Mem (O i)
  reserve : Native1 Mem R
  covers : ∀ x, A x → O false x ∨ O true x ∨ R x
  graph : Native2 Mem (fun x y => j x = y)
  inj : Function.Injective j
  cut : ∀ x, Cut (projectum β) (j x)
  stages : Stages (Tagged (fun x => A x ∧ R x) j) T
  synchronized : LowCover.Synchronized A O R j T V
  colors : ∀ i, Stages (Tagged (O i) j) (V i)

namespace LowCover

include h l in
theorem build (a : Native1 Mem A) {O : Bool → Obj β → Prop} {R : Obj β → Prop}
    (b : ∀ i, Native1 Mem (O i)) (r : Native1 Mem R)
    (e : ∀ x, A x → O false x ∨ O true x ∨ R x) :
    ∃ D : LowCover A, D.O = O ∧ D.R = R := by
  obtain ⟨j, n, inj, c⟩ := projectum_embedding h
  obtain ⟨E, exh⟩ := native_exhaustion h
  obtain ⟨G, mg, g⟩ := n.matrix3 h
  obtain ⟨u, hu⟩ := witnesses h a
  obtain ⟨v, hv⟩ := witnesses h r
  choose o ho using fun i => witnesses h (b i)
  let K := carrier h l
  refine ⟨⟨O, R, j, Window K E G u v, fun i => Window K E G (o i) (o i),
    a, b, r, e, n, inj, c, ?_, ?_, ?_⟩, rfl, rfl⟩
  · exact window_stages h (proper h l) exh mg hu.1 hv.1 c g
      (fun x => and_congr (hu.2 x) (hv.2 x))
  · exact ⟨h, proper h l, E, G, u, v, o, exh, mg, g, hu, hv, ho, rfl, fun _ => rfl⟩
  · exact fun i => window_stages h (proper h l) exh mg (ho i).1 (ho i).1 c g
      (fun x => ((ho i).2 x).trans ⟨fun k => ⟨k, k⟩, And.left⟩)

def Block (P L U W S : Obj β) :=
  ∀ x, Mem x S ↔ Mem x P ∧ ∃ z, Mem z (remove (remove L U) W) ∧ x = snd z

theorem block_exists (P L U W : Obj β) : ∃ S, Block P L U W S := by
  let Z := remove (remove L U) W
  have n := (Term.param Z).simple.bex
    ((@Term.coord (Obj β) 1 0).lift.simple.eq (simple_snd Term.last.simple))
  exact Bounded.separate (p := fun x => ∃ z, Mem z Z ∧ x = snd z) n P

theorem bounded_block {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d e : Γ → Obj β}
    (p : Term v a) (s : Term v b) (t : Term v c) (w : Term v d) (y : Term v e) :
    Bounded Mem v (fun r => Block (a r) (b r) (c r) (d r) (e r)) := by
  have k := simple_remove (simple_remove s.simple t.simple) w.simple
  have n := k.lift.bex ((Term.last (v := v)).lift.simple.eq (simple_snd Term.last.simple))
  have z := y.simple.ball ((Bounded.mem .last p.lift).conj n)
  have g := p.simple.ball (n.implies (.mem .last y.lift))
  exact (z.conj g).congr fun _ => ⟨fun ⟨u, v⟩ x => ⟨u x, fun ⟨m, f⟩ => v x m f⟩,
    fun u => ⟨fun x => (u x).mp, fun x m f => (u x).mpr ⟨m, f⟩⟩⟩

variable (D : LowCover A)

def Reserved (C : Obj β) := ∀ x, Mem x C → D.R x ∧ ¬ D.O false x ∧ ¬ D.O true x

def inner (i : Bool) (P : Obj β) :=
  positive A P ∧ negative (fun x => D.O (!i) x ∨ D.R x) P

def BoundedTail (i : Bool) (P : Obj β) :=
  ∃ a U m, D.T a U ∧ Cut (projectum β) m ∧
    ∀ t L W S, D.T t L → D.V i t W → Block P L U W S → ∃ I, InjectionTable S m I

def outer (i : Bool) (P : Obj β) :=
  positive (fun x => A x ∧ (D.O i x ∨ D.R x)) P ∧ D.BoundedTail i P

theorem input (f : D.T t L) (m : Mem z L) :
    (A (snd z) ∧ D.R (snd z)) ∧ z = pair (D.j (snd z)) (snd z) := by
  obtain ⟨x, a, rfl⟩ := (D.stages.cover z).mpr ⟨t, L, f, m⟩
  rw [snd_pair]
  exact ⟨a, rfl⟩

theorem block_labels (f : D.T t L) (b : Block P L U W S) (p : Mem x S) :
    Mem x P ∧ Mem (pair (D.j x) x) L ∧ ¬ Mem (pair (D.j x) x) U ∧
      ¬ Mem (pair (D.j x) x) W := by
  obtain ⟨g, z, mz, rfl⟩ := (b x).mp p
  obtain ⟨y, a⟩ := mem_remove.mp mz
  obtain ⟨m, v⟩ := mem_remove.mp y
  rw [← (D.input f m).2]
  exact ⟨g, m, v, a⟩

theorem block_injection (f : D.T t L) (b : Block P L U W S) :
    ∃ I, InjectionTable S (carrier h l) I := by
  obtain ⟨I, g⟩ := inverse_rows L
  have row (x i) (p : RowAt I x i) : i = D.j x := by
    have eq := (D.input f ((g _ _).mp p)).2
    rw [snd_pair] at eq
    exact (pair_eq.mp eq).1
  refine ⟨I, fun x m => ⟨D.j x, D.cut x, (g _ _).mpr (D.block_labels f b m).2.1⟩, ?_⟩
  intro x _ y _ i _ j _ a c
  rw [row x i a, row y j c, D.inj.eq_iff]

include h l in
theorem strict_tail (i : Bool) : StrictPredicate Mem (D.BoundedTail i) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let Bad := fun P U m => ∃ t L W S, D.T t L ∧ D.V i t W ∧ Block P L U W S ∧ Fails h l S m
  have n : Native3 Mem Bad := by
    let v := coords (α := Obj β) 3
    have x (k : Fin 3) := (@Term.coord (Obj β) 3 k).lift.lift.lift.lift
    have t := (Term.last (v := v)).lift.lift.lift
    have L := (Term.last (v := Bind v)).lift.lift
    have W := (Term.last (v := Bind (Bind v))).lift
    have S := Term.last (v := Bind (Bind (Bind v)))
    have b := bounded_block (x 0) L (x 1) W S
    exact ((D.stages.native.apply t L).conj (((D.colors i).native.apply t W).conj
      ((SigmaOne.matrix b).conj ((native_fails h l).apply S (x 2))))).ex.ex.ex.ex
  let v := coords (α := Obj β) 1
  have P := (@Term.coord (Obj β) 1 0).lift.lift.lift
  have a := (Term.last (v := v)).lift.lift
  have U := (Term.last (v := Bind v)).lift
  have m := Term.last (v := Bind (Bind v))
  have e := (D.stages.native.apply a U).strict
  have c := (SigmaOne.matrix (Bounded.cut h (projectum_le h) m)).strict
  apply (e.conj (c.conj (SigmaTwo.rejection (n.apply P U m)))).ex.ex.ex.congr
  intro w
  constructor
  · rintro ⟨a, U, m, u, cm, no⟩
    refine ⟨a, U, m, u, cm, fun t L W S f g b => ?_⟩
    obtain ⟨_, j⟩ := D.block_injection h l f b
    exact by_contra fun fail => no ⟨t, L, W, S, f, g, b, (fails_iff h l j cm).mpr fail⟩
  · rintro ⟨a, U, m, u, cm, all⟩
    refine ⟨a, U, m, u, cm, ?_⟩
    rintro ⟨t, L, W, S, f, g, b, fail⟩
    obtain ⟨_, j⟩ := D.block_injection h l f b
    exact (fails_iff h l j cm).mp fail (all t L W S f g b)

end LowCover

end OrdinalRecursion.Splitting
