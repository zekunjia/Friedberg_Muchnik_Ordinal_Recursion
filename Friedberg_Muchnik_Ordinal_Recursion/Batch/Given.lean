module

public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Events

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L : ObjRel4 β} {O : ObjRel4 β} {P : ObjRel4 β} {C A : ObjRel5 β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

open Issue Issue.Engine
variable {D : Machine h l E T Rq U} {p p' m B' : Obj β}

theorem token_info (s : RegularScale β T) (u : Events h E T Rq p)
    (eq : token p = Eval.pair H j) :
    ∃ r χ, Sized h E T H r χ ∧ Mem j (fst (prep H)) ∧
      Rq (prep H) j r (High.field 3 p) (High.field 4 p) ∧
      High.field 1 p = χ ∧ High.field 2 p = χ ∧ Cut (projectumCof β) r := by
  obtain ⟨H', j', k, r, χ, i, W, x, f, hj, a, _, rfl⟩ := u
  rw [(fields _ _ _ _ _ _).2.2.2.2.2] at eq
  obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp eq
  refine ⟨r, χ, ⟨k, f⟩, hj, ?_, (fields _ _ _ _ _ _).2.1, (fields _ _ _ _ _ _).2.2.1,
    (f.2.2.2.facts s).1⟩
  rw [(fields _ _ _ _ _ _).2.2.2.1, (fields _ _ _ _ _ _).2.2.2.2.1]
  exact a

theorem same_token (e : Presentation E) (s : RegularScale β T)
    (pg : Programs h Rq Rs V) (v : Events h E T Rq p) (w : Events h E T Rq p')
    (a : token p = Eval.pair H j) (b : token p' = Eval.pair H j) : p = p' := by
  obtain ⟨_, _, k, r, χ, i, W, x, f, hj, q, t, rfl⟩ := v
  obtain ⟨_, _, k', r', χ', i', W', x', f', _, q', t', rfl⟩ := w
  rw [(fields _ _ _ _ _ _).2.2.2.2.2] at a b
  obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp a
  obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp b
  obtain rfl := (e.inverse _).unique f.1 f'.1
  obtain ⟨rfl, rfl⟩ := f.2.2.2.unique s f'.2.2.2
  obtain rfl := t.unique t'
  obtain ⟨rfl, rfl⟩ := pg.request_unique _ _ _ _ _ _ _ f.2.1 hj (f.2.2.2.facts s).1 q q'
  rfl

def Gives (D : Machine h l E T Rq U) (z H j u y : Obj β) : Prop :=
  ∃ t p, D.Assigned z t p u y ∧ token p = Eval.pair H j

theorem gives_native (D : Machine h l E T Rq U) : Native5 Mem (Gives D) := by
  have args := @Term.coord (Obj β) 5
  have z := (args 0).lift.lift
  have H := (args 1).lift.lift
  have j := (args 2).lift.lift
  have u := (args 3).lift.lift
  have y := (args 4).lift.lift
  have t := (Term.last (v := (coords (α := Obj β) 5))).lift
  have p := (Term.last (v := (Bind (coords (α := Obj β) 5))))
  have eq := (simple_token p.simple).eq (Eval.simple_pair H.simple j.simple)
  exact ((D.assigned_native.apply z t p u y).conj (SigmaOne.matrix eq)).ex.ex

theorem Gives.below (g : Gives D z H j u y) : Cut (projectum β) y := by
  obtain ⟨_, _, ⟨_, _, _, _, _, b⟩, _⟩ := g
  exact (D.hit_info b).2.2

theorem Gives.unique (e : Presentation E) (s : RegularScale β T) (pg : Programs h Rq Rs V)
    (v : Gives D z H j u x) (w : Gives D z H j u y) : x = y := by
  obtain ⟨_, _, a, g⟩ := v
  obtain ⟨_, _, b, k⟩ := w
  obtain rfl := same_token e s pg (D.starts_info a.1).2 (D.starts_info b.1).2 g k
  obtain rfl := D.starts_unique a.1 b.1
  exact (D.assigned_inj a b).mp rfl

theorem Gives.side (e : Presentation E) (s : RegularScale β T)
    (pg : Programs h Rq Rs V) (sz : Sized h E T H r χ)
    (rq : Rq (prep H) j r i W) (m : Gives D z H j u y) : fst z = i := by
  obtain ⟨_, _, a, q⟩ := m
  obtain ⟨_, _, v, hj, b, _, _, hr⟩ := token_info s (D.starts_info a.1).2 q
  obtain ⟨rfl, rfl⟩ := v.unique e s sz
  exact a.2.1.symm.trans (pg.request_unique _ _ _ _ _ _ _ v.choose_spec.2.1 hj hr b rq).1

theorem result_for (D : Machine h l E T Rq U) (z : Obj β)
    (sz : Sized h E T H r χ) (hj : Mem j (fst (prep H))) (rq : Rq (prep H) j r i W)
    (e : Presentation E) :
    ∃ t p F, D.Result (Eval.pair i z) t p F ∧ token p = Eval.pair H j ∧
      High.field 1 p = χ ∧ High.field 4 p = W ∧ High.field 2 p = χ := by
  obtain ⟨k, f⟩ := sz
  have hk := e.list.domain _ _ f.1
  have cj : Cut (projectum β) j :=
    (isOrdinal_toZFSet _).isTransitive.mem_trans hj (f.2.1.cut h)
  obtain ⟨a, ha, ek⟩ := (cut_iff h (projectum_le h) _).mp hk
  obtain ⟨b, hb, ej⟩ := (cut_iff h (projectum_le h) _).mp cj
  have hp := code_lt_projectum h ha hb
  let q := point h (hp.trans_le (projectum_le h))
  let p := packet q χ χ i W (Eval.pair H j)
  have g : Reads (projectum β) q k j := by
    rw [ek, ej]
    exact (reads_point h _ _ _).mpr ⟨hp, rfl⟩
  have a : Events h E T Rq p := ⟨H, j, k, r, χ, i, W, q, f, hj, rq, g, rfl⟩
  obtain ⟨t, v, _⟩ := D.first (Eval.pair i z) a
  have u := fields q χ χ i W (Eval.pair H j)
  obtain ⟨F, m⟩ := D.result_total v (u.2.2.2.1.trans (fst_pair _ _).symm)
  exact ⟨t, p, F, m, u.2.2.2.2.2, u.2.1, u.2.2.2.2.1, u.2.2.1⟩

theorem gives_iff (e : Presentation E) (s : RegularScale β T) (pg : Programs h Rq Rs V)
    (a : D.Result z t p F) (q : token p = Eval.pair H j) :
    Gives D z H j u y ↔ RowAt F u y := by
  rw [D.result_row a]
  constructor
  · rintro ⟨_, _, w, b⟩
    obtain rfl := same_token e s pg (D.starts_info a.1).2 (D.starts_info w.1).2 q b
    obtain rfl := D.starts_unique a.1 w.1
    exact w
  · exact fun g => ⟨_, _, g, q⟩

noncomputable def rawIndex (X : Obj β) := field 1 (fst X)
noncomputable def capacity (X : Obj β) := field 2 (fst X)
noncomputable def identity (X : Obj β) := field 3 (fst X)
noncomputable def bits (X : Obj β) := Single.tail 4 (fst X)

theorem record_fields :
    rawIndex (record B r χ H S w) = r ∧ capacity (record B r χ H S w) = χ ∧
    identity (record B r χ H S w) = H ∧ bits (record B r χ H S w) = S := by
  simp only [rawIndex, capacity, identity, bits, record, Eval.quintuple, field, Single.tail,
    fst_pair, snd_pair, and_self]

def Raw (D : Machine h l E T Rq U) (z X j u y : Obj β) :=
  Cut (projectum β) (capacity X) ∧ Mem j (capacity X) ∧ Mem u (capacity X) ∧
    RowAt (bits X) j u ∧ Gives D z (identity X) j u y

theorem raw_native (D : Machine h l E T Rq U) : Native5 Mem (Raw D) := by
  have v := @Term.coord (Obj β) 5
  have x := simple_fst (v 1).simple
  have c := simple_field 2 x
  have subset := (cut_simple h (l.proper h) c).conj
    ((c.mem_term (v 2)).conj (c.mem_term (v 3)))
  have sel := ((v 2).simple_pair (v 3)).mem (Single.simple_tail 4 x)
  have g := Single.native5_simple (gives_native D) (v 0).simple (simple_field 3 x)
    (v 2).simple (v 3).simple (v 4).simple
  exact ((SigmaOne.matrix subset).conj ((SigmaOne.matrix sel).conj g)).congr
    (by intro w; simp only [Raw, capacity, bits, identity, RowAt, and_assoc])

end

end OrdinalRecursion.Batch
