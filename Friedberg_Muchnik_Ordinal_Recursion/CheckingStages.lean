module

public import Friedberg_Muchnik_Ordinal_Recursion.NativeTrace
public import Friedberg_Muchnik_Ordinal_Recursion.NativeStages

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order ZFSet

universe u

variable {β μ δ : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {D H : Obj β} {x y : Γ → Obj β}

theorem InjectionTable.bounded_binary (h : IsSuccLimit β) (l : CofBelow β)
    (hm : μ < projectum β) (hd : δ < projectum β)
    (inj : InjectionTable D (point h (hm.trans_le (projectum_le h))) H)
    {P : Obj β → Obj β → Prop} (n : Native2 Mem P) (hx : Term v x) (hy : Term v y) :
    Bounded Mem v (fun w => Mem (x w) D ∧ Cut δ (y w) ∧ P (x w) (y w)) := by
  let m := point h (hm.trans_le (projectum_le h))
  let R := fun i j => ∃ a, Mem a D ∧ RowAt H a i ∧ P a j
  have nr : Native2 Mem R := by
    have t := @Term.coord (Obj β) 2
    exact ((SigmaOne.matrix (.mem .last (.param D))).conj
      ((SigmaOne.matrix (.rowAt (.param H) .last (t 0).lift)).conj
        (n.apply .last (t 1).lift))).ex
  have b := (l.ordinal_trace h).bounded_binary h hm hd nr (Term.last (v := v)) hy.lift
  have r := (Term.param m).simple.bex
    ((Bounded.rowAt (.param H) hx.lift .last).conj b)
  apply ((Bounded.mem hx (.param D)).conj r).congr
  intro w
  constructor
  · rintro ⟨a, i, hi, hk, _, hc, z, hz, he, hp⟩
    have ex := (inj.2 _ a _ hz _ hi _ hi hk he).mpr rfl
    exact ⟨a, hc, ex.symm ▸ hp⟩
  · rintro ⟨a, b, c⟩
    obtain ⟨i, hi, hk⟩ := inj.1 _ a
    exact ⟨a, i, hi, hk, hi, b, _, a, hk, c⟩

def BinaryTable (D : Obj β) (δ : Ordinal.{u}) (P : Obj β → Obj β → Prop)
    (T : Obj β) : Prop :=
  ∀ r, Mem r T ↔ ∃ a i, r = Eval.pair a i ∧ Mem a D ∧ Cut δ i ∧ P a i

theorem InjectionTable.binary_table (h : IsSuccLimit β) (l : CofBelow β)
    (hm : μ < projectum β) (hd : δ < projectum β)
    (inj : InjectionTable D (point h (hm.trans_le (projectum_le h))) H)
    {P : Obj β → Obj β → Prop} (n : Native2 Mem P) :
    ∃ T, BinaryTable D δ P T := by
  let d := point h (hd.trans_le (projectum_le h))
  let B : Obj β := ⟨ZFSet.prod D.val d.val, (S_rudClosed _).prod D.property d.property⟩
  let p := fun r => ∃ a i, r = Eval.pair a i ∧ Mem a D ∧ Cut δ i ∧ P a i
  have b : Bounded Mem (coords 1) (fun w => p (w 0)) := by
    have r := @Term.coord (Obj β) 1 0
    have a := Term.last (v := coords (α := Obj β) 1)
    have q := r.lift.lift.simple.eq (Eval.simple_pair a.lift.simple Term.last.simple)
    have t := inj.bounded_binary h l hm hd n a.lift .last
    apply ((Term.param D).simple.bex ((Term.param d).simple.bex (q.conj t))).congr
    intro w
    exact ⟨fun ⟨u, _, i, _, hu⟩ => ⟨u, i, hu⟩,
      fun ⟨u, i, hr, hx, hi, hp⟩ => ⟨u, hx, i, hi, hr, hx, hi, hp⟩⟩
  obtain ⟨T, ht⟩ := b.separate (p := p) B
  refine ⟨T, fun r => (ht r).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨a, i, rfl, ha, hi, _⟩
  exact pair_mem_prod.mpr ⟨ha, hi⟩

namespace Approximates

variable {E : Obj β → Obj β → Prop} {F : Obj β → Obj β → Obj β → Prop}
  {a T : Obj β}

def Bit (F : Obj β → Obj β → Obj β → Prop) (a x i : Obj β) : Prop :=
  ∃ A, F a i A ∧ Mem x A

def Table (F : Obj β → Obj β → Obj β → Prop) (a D T : Obj β) : Prop :=
  BinaryTable D (c β) (Bit F a) T

theorem table_exists (h : IsSuccLimit β) (l : CofBelow β) (e : Approximates E F)
    (hm : μ < projectum β)
    (inj : InjectionTable D (point h (hm.trans_le (projectum_le h))) H)
    (a : Obj β) : ∃ T, Table F a D T := by
  have t := @Term.coord (Obj β) 2
  exact inj.binary_table h l hm l.1 (P := Bit F a)
    ((e.native.apply (.param a) (t 1).lift .last).conj (.matrix (.mem (t 0).lift .last))).ex

theorem table_ordinal (h : IsSuccLimit β) (l : CofBelow β) (e : Approximates E F)
    (hm : μ < projectum β) (a : Obj β) :
    ∃ T, Table F a (point h (hm.trans_le (projectum_le h))) T := by
  have hμ := hm.trans_le (projectum_le h)
  obtain ⟨G, hg⟩ := (InternalTarget.refl h hμ).table h hμ hμ
  exact e.table_exists h l hm hg a

theorem Table.unique {U : Obj β} (t : Table F a D T) (u : Table F a D U) : T = U :=
  obj_ext (fun r => (t r).trans (u r).symm)

def Shape (D B T : Obj β) : Prop :=
  ∀ r, Mem r T → ∃ x, Mem x D ∧ ∃ i, Mem i B ∧ r = Eval.pair x i

theorem shape_bounded {D B T : Γ → Obj β} (hd : Term v D) (hb : Term v B) (ht : Term v T) :
    Bounded Mem v (fun w => Shape (D w) (B w) (T w)) := by
  have r := Term.last (v := v)
  have x := Term.last (v := Bind v)
  exact ht.simple.ball (hd.lift.simple.bex (hb.lift.lift.simple.bex
    (r.lift.lift.simple.eq (Eval.simple_pair x.lift.simple Term.last.simple))))

theorem table_iff (e : Approximates E F) {B : Obj β} (b : B.val = (c β).toZFSet) :
    Table F a D T ↔ Shape D B T ∧
      ∀ x i A, Mem x D → F a i A → (Mem (Eval.pair x i) T ↔ Mem x A) := by
  have hc (i : Obj β) : Mem i B ↔ Cut (c β) i := by rw [Mem, b]; rfl
  constructor
  · intro t
    constructor
    · intro r hr
      obtain ⟨x, i, he, hx, hi, _⟩ := (t r).mp hr
      exact ⟨x, hx, i, (hc i).mpr hi, he⟩
    · intro x i A hx ha
      refine ⟨fun ht => ?_, fun hm => (t _).mpr ⟨_, _, rfl, hx, e.domain _ _ _ ha, A, ha, hm⟩⟩
      obtain ⟨y, j, hp, _, hi, B', hb, hm⟩ := (t _).mp ht
      obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp hp
      exact (e.total a i hi).unique hb ha ▸ hm
  · rintro ⟨shape, test⟩ r
    constructor
    · intro hr
      obtain ⟨x, hx, i, hi, rfl⟩ := shape r hr
      obtain ⟨A, ha, _⟩ := e.total a i ((hc i).mp hi)
      exact ⟨_, _, rfl, hx, (hc i).mp hi, A, ha, (test _ _ _ hx ha).mp hr⟩
    · rintro ⟨x, i, rfl, hx, _, A, ha, hm⟩
      exact (test _ _ _ hx ha).mpr hm

theorem table_rejection (h : IsSuccLimit β) (l : CofBelow β) (e : Approximates E F)
    {a D T : Γ → Obj β} (ha : Term v a) (hd : Term v D) (ht : Term v T) :
    SigmaOne Mem v (fun w => ¬ Table F (a w) (D w) (T w)) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let B := point h (l.1.trans_le (projectum_le h))
  have x := Term.last (v := v)
  have i := Term.last (v := Bind v)
  have m := (Eval.simple_pair x.lift.lift.simple i.lift.simple).mem ht.lift.lift.lift.simple
  have q := (Pairing.bounded_equiv m (.mem x.lift.lift .last)).neg
  have fail := ((SigmaOne.matrix (.mem x.lift.lift hd.lift.lift.lift)).conj
    ((e.native.apply ha.lift.lift.lift i.lift .last).conj (.matrix q))).ex.ex.ex
  apply ((SigmaOne.matrix (shape_bounded hd (.param B) ht).neg).disj fail).congr
  intro w
  rw [e.table_iff (B := B) rfl]
  simp only [not_and_or, not_forall, exists_prop]

end Approximates

end

end OrdinalRecursion
