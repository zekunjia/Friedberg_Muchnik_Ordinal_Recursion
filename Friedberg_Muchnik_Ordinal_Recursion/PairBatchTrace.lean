module

public import Friedberg_Muchnik_Ordinal_Recursion.PairBatchDisplay
public import Friedberg_Muchnik_Ordinal_Recursion.LongRectangle
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : Operation β} {V : Display β}
  {L : Single.LiveMap β} {O : Omissions β} {P : Single.Instruction β} {C A : Single.Checked β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

variable {Γ : Type (u+1)} {v : Scope Γ (Obj β)}
  {f g p q : Γ → Obj β} {δ ρ : Ordinal.{u}} {R : Obj β → Obj β → Obj β → Prop}

def Grid (positive : Bool) (R : Obj β → Obj β → Obj β → Prop) (a X Y F : Obj β) : Prop :=
  Cut (projectum β) X ∧ Cut (projectum β) Y ∧
    ∀ z, Mem z F ↔ Mem z (productObj X Y) ∧ TraceSign positive (R a (fst z) (snd z))

theorem Grid.row {b : Bool} (m : Grid b R a X Y F) :
    RowAt F i j ↔ Mem i X ∧ Mem j Y ∧ TraceSign b (R a i j) := by
  rw [RowAt, Scale.orderedObj_eval, m.2.2, fst_pair, snd_pair]
  exact (and_congr_left' (show Mem (Eval.pair i j) (productObj X Y) ↔ Mem i X ∧ Mem j Y from
    pair_mem_prod)).trans and_assoc

theorem grid_total (h : IsSuccLimit β) (l : CofBelow β) (b : Bool) (n : Native3 Mem R)
    (cx : Cut (projectum β) X) (cy : Cut (projectum β) Y) (a : Obj β) :
    ∃! F, Grid b R a X Y F := by
  obtain ⟨δ, hd, rfl⟩ := (cut_iff h (projectum_le h) _).mp cx
  obtain ⟨ρ, hr, rfl⟩ := (cut_iff h (projectum_le h) _).mp cy
  have p := @Term.coord (Obj β) 2
  have native : Native2 Mem (fun a z => R a (fst z) (snd z)) :=
    n.on_simple (p 0).simple (simple_fst (p 1).simple) (simple_snd (p 1).simple)
  obtain ⟨V, _, e⟩ := native.strict_trace_test h l b
  obtain ⟨_, inj⟩ := Long.rectangle_table h hd hr
  obtain ⟨⟨F, m, u⟩, eq⟩ := e (code_lt_projectum h hd hr) inj a
  exact ⟨F, ⟨cx, cy, (eq F).mp m⟩, fun _ t => u _ ((eq _).mpr t.2.2)⟩

theorem grid_strict (h : IsSuccLimit β) (l : CofBelow β) (b : Bool) (n : Native3 Mem R)
    (ha : Simple v f) (hx : Simple v g) (hy : Simple v p) (hf : Simple v q) :
    SigmaTwo Mem v (fun w => Grid b R (f w) (g w) (p w) (q w)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := @Term.coord (Obj β) 2
  have native : Native2 Mem (fun a z => R a (fst z) (snd z)) :=
    n.on_simple (t 0).simple (simple_fst (t 1).simple) (simple_snd (t 1).simple)
  obtain ⟨V, m, e⟩ := native.strict_trace_test h l b
  have c := @Term.coord (Obj β) 3
  have y := m (c 0) (c 1) (c 2)
  have check : SigmaTwo Mem v (fun w => V (f w) (productObj (g w) (p w)) (q w)) := by
    refine y.subst_simple (f := fun w => ![f w, productObj (g w) (p w), q w]) ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ha
    · exact Long.simple_product hx hy
    · exact hf
  have a := (SigmaOne.matrix (cut_simple h (l.proper h) hx)).strict
  have d := (SigmaOne.matrix (cut_simple h (l.proper h) hy)).strict
  refine (a.conj (d.conj check)).congr ?_
  intro w
  refine and_congr_right fun x => and_congr_right fun y => ?_
  obtain ⟨δ, hd, ex⟩ := (cut_iff h (projectum_le h) _).mp x
  obtain ⟨ρ, hr, ey⟩ := (cut_iff h (projectum_le h) _).mp y
  obtain ⟨_, inj⟩ := Long.rectangle_table h hd hr
  rw [← ex, ← ey] at inj
  exact (e (code_lt_projectum h hd hr) inj (f w)).2 _

def BoundedRange (β δ ρ : Ordinal.{u}) :=
  ∀ f, NativeMap β δ ρ f → ∃ j < ρ, ∀ i < δ, f i < j

theorem bounded_d (h : IsSuccLimit β) (hd : δ < d β) : BoundedRange β δ (projectum β) := by
  intro f m
  by_contra bad
  apply hd.not_ge
  refine recCof_min ⟨hd.le.trans (d_le h), f, m, ?_⟩
  intro j hj
  by_contra no
  exact bad ⟨j, hj, fun i hi => lt_of_not_ge fun le => no ⟨i, hi, le⟩⟩

theorem partial_bounds (h : IsSuccLimit β) (l : CofBelow β)
    (hd : δ < projectum β) (hr : ρ ≤ projectum β) (pos : 0 < ρ)
    (bd : BoundedRange β δ ρ) {F : Obj β → Obj β → Prop} (nn : Native2 Mem F) :
    ∃ a, Cut ρ a ∧ ∀ i, Cut δ i → (∃ x, Cut ρ x ∧ F i x) →
      ∃ x, Mem x a ∧ F i x := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have hp := projectum_le h
  have r := hr.trans hp
  have d := hd.le.trans hp
  have t := @Term.coord (Obj β) 2
  have m : Native2 Mem (fun i x => Cut ρ x ∧ F i x) :=
    (SigmaOne.matrix (Bounded.cut h r (t 1))).conj nn
  have n : Native1 Mem (fun i => ∃ x, Cut ρ x ∧ F i x) :=
    (m.apply (Term.coord 0).lift .last).ex
  obtain ⟨X, eq⟩ := native_trace h l hd n
  let G := fun i x => Cut δ i ∧ Cut ρ x ∧ (F i x ∨ (¬Mem i X ∧ x = zeroObj h))
  have g : Native2 Mem G := by
    have alt := (Bounded.mem (R := Mem) (t 0) (.param X)).neg.conj (.eq (t 1) (.param (zeroObj h)))
    exact (SigmaOne.matrix (Bounded.cut h d (t 0))).conj
      ((SigmaOne.matrix (Bounded.cut h r (t 1))).conj (SigmaOne.disj nn (.matrix alt)))
  have total (i) (hi : Cut δ i) : ∃ x, G i x := by
    by_cases v : Mem i X
    · obtain ⟨_, x, hx, m⟩ := (eq i).mpr v
      exact ⟨x, hi, hx, .inl m⟩
    · exact ⟨_, hi, (cut_point h h.pos).mpr pos, .inr ⟨v, rfl⟩⟩
  obtain ⟨H, nh, sub, one⟩ := uniformization h G g
  obtain ⟨f, hf, v⟩ := NativeMap.of_relation h d r nh
    (fun _ _ a => (sub _ _ a).1) (fun _ _ a => (sub _ _ a).2.1)
    (fun _ hi => one _ (total _ hi))
  obtain ⟨j, hj, k⟩ := bd f hf
  refine ⟨point h (hj.trans_le r), (cut_point h _).mpr hj, ?_⟩
  intro i hi q
  obtain ⟨o, ho, rfl⟩ := (cut_iff h d i).mp hi
  let x := point h ((hf.maps o ho).trans_le r)
  have witness : Graph δ f (point h (ho.trans_le d)) x := ⟨o, ho, rfl, rfl⟩
  have a := (sub _ _ ((v _ _).mp witness)).2.2
  exact ⟨x, (point_mem h _ _).mpr (k _ ho), a.resolve_right
    (fun fail => fail.1 ((eq _).mp ⟨hi, q⟩))⟩

theorem bound_rectangle (h : IsSuccLimit β) (l : CofBelow β) {α η : Ordinal.{u}}
    (ha : α < projectum β) (hb : η < projectum β)
    (hr : ρ ≤ projectum β) (pos : 0 < ρ) (bd : BoundedRange β (Pairing.code α η) ρ)
    (nn : Native3 Mem R) :
    ∃ a, Cut ρ a ∧ ∀ i, Cut α i → ∀ j, Cut η j → (∃ x, Cut ρ x ∧ R i j x) →
      ∃ x, Mem x a ∧ R i j x := by
  let F := fun k x => ∃ i j, Reads (projectum β) k i j ∧ R i j x
  have n : Native2 Mem F := by
    have c := @Term.coord (Obj β) 2
    have i := (Term.last (v := coords (α := Obj β) 2)).lift
    have rd := bounded_reads h (l.proper h) (c 0).lift.lift i .last
    exact ((SigmaOne.matrix rd).conj (nn.apply i .last (c 1).lift.lift)).ex.ex
  have hp := projectum_le h
  have ht := code_lt_projectum h ha hb
  obtain ⟨a, hc, f⟩ := partial_bounds h l ht hr pos bd n
  refine ⟨a, hc, ?_⟩
  rintro i hi j hj ⟨x, hx, p⟩
  obtain ⟨o, ho, rfl⟩ := (cut_iff h (ha.le.trans hp) _).mp hi
  obtain ⟨u, hu, rfl⟩ := (cut_iff h (hb.le.trans hp) _).mp hj
  have lt := code_lt_rectangle ho hu
  let k := point h ((lt.trans ht).trans_le hp)
  have q : Reads (projectum β) k (point h (ho.trans_le (ha.le.trans hp)))
      (point h (hu.trans_le (hb.le.trans hp))) := (reads_point h _ _ _).mpr ⟨lt.trans ht, rfl⟩
  obtain ⟨b, m, y, z, r, v⟩ := f k ((cut_point h _).mpr lt) ⟨x, hx, _, _, q, p⟩
  obtain ⟨rfl, rfl⟩ := q.determines r
  exact ⟨b, m, v⟩

end

end OrdinalRecursion.Batch
