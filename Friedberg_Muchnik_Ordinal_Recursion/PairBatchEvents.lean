module

public import Friedberg_Muchnik_Ordinal_Recursion.PairBatchIndex
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : Operation β} {V : Display β}
  {L : Single.LiveMap β} {O : Omissions β} {P : Single.Instruction β} {C A : Single.Checked β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

open Issue

noncomputable def data (B a b g : Obj β) := Eval.pair B (Eval.pair a (Eval.pair b g))
noncomputable def keyData (n G Y w : Obj β) := Eval.pair n (Eval.pair G (Eval.pair Y w))
noncomputable def prep (H : Obj β) := fst (field 2 H)
noncomputable def protect (H : Obj β) := Single.tail 3 (field 2 H)

theorem prep_key {g : Obj β} : prep (keyData n G (data B a b g) w) = B := by
  simp only [prep, keyData, data, field, snd_pair, fst_pair]
theorem protect_key {g : Obj β} : protect (keyData n G (data B a b g) w) = g := by
  simp only [protect, keyData, data, field, Single.tail, snd_pair, fst_pair]

theorem width_le (h : IsSuccLimit β) : width β ≤ projectum β := by
  unfold width
  split
  · exact le_rfl
  · exact d_le h

theorem Prepared.cut (h : IsSuccLimit β) (v : Prepared B) : Cut (projectum β) (fst B) :=
  toZFSet_subset_toZFSet_iff.mpr (width_le h) v.2

variable {Γ : Type (u+1)} {v : Scope Γ (Obj β)} {m f q c : Γ → Obj β}

theorem simple_prep (hm : Simple v m) : Simple v (fun w => prep (m w)) :=
  simple_fst (simple_field 2 hm)
theorem simple_protect (hm : Simple v m) : Simple v (fun w => protect (m w)) :=
  Single.simple_tail 3 (simple_field 2 hm)

theorem cut_simple (h : IsSuccLimit β) {δ : Ordinal.{u}} (hd : δ < β) (hm : Simple v m) :
    Bounded Mem v (fun w => Cut δ (m w)) :=
  hm.mem (Term.param (point h hd)).simple

theorem bounded_prepared (h : IsSuccLimit β) (l : CofBelow β) (hm : Simple v m) :
    Bounded Mem v (fun w => Prepared (m w)) :=
  (hm.eq (Eval.simple_pair (simple_fst hm) (simple_snd hm))).conj
    (cut_simple h ((width_le h).trans_lt (l.proper h)) (simple_fst hm))

def Keyed (h : IsSuccLimit β) (E : Obj β → Obj β → Prop) (T : Ordinal.{u} → Ordinal.{u})
    (H k r χ : Obj β) : Prop :=
  E k H ∧ Prepared (prep H) ∧ Cut (projectum β) (protect H) ∧
    Index h T k (fst (prep H)) (protect H) r χ

def Sized (h : IsSuccLimit β) (E : Obj β → Obj β → Prop) (T : Ordinal.{u} → Ordinal.{u})
    (H r χ : Obj β) : Prop := ∃ k, Keyed h E T H k r χ

theorem keyed_native (h : IsSuccLimit β) (l : CofBelow β) (e : Presentation E) (s : RegularScale β T) :
    Native4 Mem (Keyed h E T) := by
  have t := @Term.coord (Obj β) 4
  have B := simple_prep (t 0).simple
  have g := simple_protect (t 0).simple
  have ind := Single.Native5_simple (index_native h l s) (t 1).simple (simple_fst B) g
    (t 2).simple (t 3).simple
  exact (e.native.apply (t 1) (t 0)).conj ((SigmaOne.matrix (bounded_prepared h l B)).conj
    ((SigmaOne.matrix (cut_simple h (l.proper h) g)).conj ind))

theorem sized_native (h : IsSuccLimit β) (l : CofBelow β) (e : Presentation E) (s : RegularScale β T) :
    Native3 Mem (Sized h E T) := by
  have t := @Term.coord (Obj β) 3
  exact ((keyed_native h l e s).apply (t 0).lift .last (t 1).lift (t 2).lift).ex

theorem sized_exists (h : IsSuccLimit β) (e : Presentation E) (s : RegularScale β T)
    (p : Prepared (prep H)) (cg : Cut (projectum β) (protect H)) :
    ∃ r χ, Sized h E T H r χ := by
  obtain ⟨k, j, _⟩ := e.inverse H
  obtain ⟨r, χ, m⟩ := index_exists h s (e.list.domain _ _ j) (p.cut h) cg
  exact ⟨r, χ, k, j, p, cg, m⟩

theorem Sized.unique (e : Presentation E) (s : RegularScale β T) {r' χ' : Obj β}
    (p : Sized h E T H r χ) (q : Sized h E T H r' χ') : r = r' ∧ χ = χ' := by
  obtain ⟨k, m, _, _, f⟩ := p
  obtain ⟨u, n, _, _, g⟩ := q
  obtain rfl := (e.inverse _).unique m n
  exact f.unique s g

theorem Sized.facts (s : RegularScale β T) (p : Sized h E T H r χ) :
    Cut (d β) r ∧ (theta β ≤ d β → r = zeroObj h) ∧
      (d β < theta β → Graph (d β) T r χ) ∧ Mem (fst (prep H)) χ ∧ Mem (protect H) χ ∧
      ∃ i, ∃ hi : i < d β, χ = point h ((s.native.maps i hi).trans_le (projectum_le h)) := by
  obtain ⟨_, _, _, _, v⟩ := p
  obtain ⟨a, b, c, g, d⟩ := v.facts s
  exact ⟨a, b, c, g.2.1, g.2.2, d⟩

def Events (h : IsSuccLimit β) (E : Obj β → Obj β → Prop) (T : Ordinal.{u} → Ordinal.{u})
    (Rq : Operation β) (p : Obj β) : Prop :=
  ∃ H j k r χ i W x, Keyed h E T H k r χ ∧ Mem j (fst (prep H)) ∧
    Rq (prep H) j r i W ∧ Reads (projectum β) x k j ∧
    p = packet x χ χ i W (Eval.pair H j)

theorem events_native (h : IsSuccLimit β) (l : CofBelow β) (e : Presentation E)
    (s : RegularScale β T) (pg : Programs h Rq Rs V) :
    Native1 Mem (Events h E T Rq) := by
  have args := @Term.coord (Obj β) 1
  have p := (args 0).lift.lift.lift.lift.lift.lift.lift.lift
  have H := (Term.last (v := (coords (α := Obj β) 1))).lift.lift.lift.lift.lift.lift.lift
  have j := (Term.last (v := (Bind (coords (α := Obj β) 1)))).lift.lift.lift.lift.lift.lift
  have k := (Term.last (v := (Bind (Bind (coords (α := Obj β) 1))))).lift.lift.lift.lift.lift
  have r := (Term.last (v := (Bind (Bind (Bind (coords (α := Obj β) 1)))))).lift.lift.lift.lift
  have χ := (Term.last (v := (Bind (Bind (Bind (Bind (coords (α := Obj β) 1))))))).lift.lift.lift
  have i := (Term.last (v := (Bind (Bind (Bind (Bind (Bind (coords (α := Obj β) 1)))))))).lift.lift
  have W := (Term.last (v := (Bind (Bind (Bind (Bind (Bind (Bind (coords (α := Obj β) 1))))))))).lift
  have x := (Term.last (v := (Bind (Bind (Bind (Bind (Bind (Bind (Bind (coords (α := Obj β) 1))))))))))
  have B := simple_prep H.simple
  have rq := Single.Native5_simple pg.request B j.simple r.simple i.simple W.simple
  have pos := (simple_fst B).mem_term j
  have id := Eval.simple_pair H.simple j.simple
  have shape := p.simple.eq (Eval.simple_pair x.simple (Eval.simple_pair χ.simple
    (Eval.simple_pair χ.simple (Eval.simple_pair i.simple (Eval.simple_pair W.simple id)))))
  have name := (keyed_native h l e s).apply H k r χ
  have rank := bounded_reads h (l.proper h) x k j
  exact (name.conj ((SigmaOne.matrix pos).conj (rq.conj ((SigmaOne.matrix rank).conj
    (SigmaOne.matrix shape))))).ex.ex.ex.ex.ex.ex.ex.ex

theorem paired_below {μ : Ordinal.{u}} (h : IsSuccLimit β) (mc : MCardinal β μ)
    (hw : ω ≤ μ) (p : Reads (projectum β) x a b) (ha : Cut μ a) (hb : Cut μ b) :
    Cut μ x := by
  obtain ⟨j, _, eq, u, v⟩ := p
  obtain ⟨i, hi, m⟩ := mem_toZFSet_iff.mp ha
  obtain ⟨t, ht, n⟩ := mem_toZFSet_iff.mp hb
  obtain rfl := toZFSet_injective (u.trans m.symm)
  obtain rfl := toZFSet_injective (v.trans n.symm)
  have bound := code_lt_cardinal h mc hw hi ht
  rw [code_G] at bound
  exact mem_toZFSet_iff.mpr ⟨_, bound, eq⟩

theorem event_family (h : IsSuccLimit β) (l : CofBelow β) (e : Presentation E)
    (s : RegularScale β T) (pg : Programs h Rq Rs V) :
    Family h (projectum β) (Events h E T Rq) := by
  refine ⟨events_native h l e s pg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨H, j, k, r, χ, i, W, x, g, hj, rq, p, rfl⟩ ⟨H', j', k', r', χ', i', W', x', g', _, rq', p', rfl⟩ eq
    rw [(fields _ _ _ _ _ _).1, (fields _ _ _ _ _ _).1] at eq
    subst x'
    obtain ⟨rfl, rfl⟩ := p.determines p'
    obtain rfl := e.list.single _ _ _ g.1 g'.1
    obtain ⟨rfl, rfl⟩ := g.2.2.2.unique s g'.2.2.2
    obtain ⟨rfl, rfl⟩ := pg.request_unique _ _ _ _ _ _ _ g.2.1 hj (g.2.2.2.facts s).1 rq rq'
    rfl
  · rintro _ ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨o, ho, eq, _⟩, rfl⟩
    rw [(fields _ _ _ _ _ _).1]
    exact mem_toZFSet_iff.mpr ⟨o, ho, eq⟩
  · rintro _ ⟨_, _, _, _, _, _, _, _, g, _, _, _, rfl⟩
    obtain ⟨j, hj, eq⟩ := (g.2.2.2.facts s).2.2.2.2
    rw [(fields _ _ _ _ _ _).2.1, eq]
    exact (cut_point h _).mpr (s.native.maps _ hj)
  · rintro _ ⟨_, _, _, _, _, _, _, _, g, _, _, _, rfl⟩
    obtain ⟨j, hj, eq⟩ := (g.2.2.2.facts s).2.2.2.2
    rw [(fields _ _ _ _ _ _).2.1, eq]
    exact (point_mem h _ _).mpr (zero_le.trans_lt (s.lower _ hj))
  · rintro _ ⟨_, _, _, _, _, _, _, _, g, hj, p, _, rfl⟩
    rw [(fields _ _ _ _ _ _).2.2.2.2.1]
    exact (pg.requests _ _ _ _ _ g.2.1 hj (g.2.2.2.facts s).1 p).2
  · rintro _ ⟨_, _, _, _, _, _, _, _, g, _, _, _, rfl⟩
    obtain ⟨j, hj, eq⟩ := (g.2.2.2.facts s).2.2.2.2
    rw [(fields _ _ _ _ _ _).2.2.1, eq]
    exact ⟨_, s.native.maps _ hj, s.cardinal _ hj,
      (s.cardinal _ hj).isSuccLimit h ((le_max_right _ _).trans (s.lower _ hj).le), rfl⟩
  · rintro _ ⟨H, j, k, r, χ, i, W, x, g, hj, _, f, rfl⟩ q ⟨u, hu, v⟩
    obtain ⟨_, _, _, ⟨a, b, _⟩, o, ho, rfl⟩ := g.2.2.2.facts s
    have mc := s.cardinal o ho
    have hw := (le_max_right _ _).trans (s.lower _ ho).le
    rw [(fields _ _ _ _ _ _).2.1] at hu
    rw [(fields _ _ _ _ _ _).1] at v
    rw [(fields _ _ _ _ _ _).2.2.1]
    exact paired_below h mc hw v (paired_below h mc hw f a
      ((isOrdinal_toZFSet _).isTransitive.mem_trans hj b)) hu

abbrev Machine (h : IsSuccLimit β) (l : CofBelow β) (E : Obj β → Obj β → Prop)
    (T : Ordinal.{u} → Ordinal.{u}) (Rq : Operation β) (U : Obj β → Obj β → Prop) :=
  Issue.Engine h l (le_refl (projectum β)) (Events h E T Rq) U

end

end OrdinalRecursion.Batch
