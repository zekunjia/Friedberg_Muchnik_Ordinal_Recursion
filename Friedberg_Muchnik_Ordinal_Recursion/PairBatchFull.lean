module

public import Friedberg_Muchnik_Ordinal_Recursion.PairBatchSelect
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : Operation β} {V : Display β}
  {L : Single.LiveMap β} {O : Omissions β} {P : Single.Instruction β} {C A : Single.Checked β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

variable {D : Machine h l E T Rq U} {g : Obj β}

def Full (D : Machine h l E T Rq U) (Rs : Operation β) (V : Display β) (C : Single.Checked β)
    (z n G X : Obj β) :=
  ∃ Y u r χ S, C z n G Y u ∧ Sized h E T (keyData n G Y u) r χ ∧
    Select D Rs V z (keyData n G Y u) χ S ∧
    X = content (fst Y) r χ (keyData n G Y u) S

theorem content_inj {B' r' χ' H' S' : Obj β} :
    content B r χ H S = content B' r' χ' H' S' ↔
      B = B' ∧ r = r' ∧ χ = χ' ∧ H = H' ∧ S = S' := by
  simp only [content, Eval.pair_eq]

namespace Setup
variable (p : Setup D Rs V P C)
include p

theorem full_strict :
    SigmaTwo Mem (coords 4) (fun w => Full D Rs V C (w 0) (w 1) (w 2) (w 3)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have args := @Term.coord (Obj β) 4
  have z := (args 0).lift.lift.lift.lift.lift
  have n := (args 1).lift.lift.lift.lift.lift
  have G := (args 2).lift.lift.lift.lift.lift
  have X := (args 3).lift.lift.lift.lift.lift
  have Y := (Term.last (v := (coords (α := Obj β) 4))).lift.lift.lift.lift
  have u := (Term.last (v := (Bind (coords (α := Obj β) 4)))).lift.lift.lift
  have r := (Term.last (v := (Bind (Bind (coords (α := Obj β) 4))))).lift.lift
  have χ := (Term.last (v := (Bind (Bind (Bind (coords (α := Obj β) 4)))))).lift
  have S := (Term.last (v := (Bind (Bind (Bind (Bind (coords (α := Obj β) 4)))))))
  have pass := (SigmaTwo.rejection (p.proposal.rejection.apply z n G Y u)).congr
    (fun _ => not_not)
  have H := Eval.simple_pair n.simple (Eval.simple_pair G.simple (Eval.simple_pair Y.simple u.simple))
  have sz := (sized_native h l p.names p.scale).on_simple H r.simple χ.simple
  have select := select_strict D p.names p.scale p.programs z H χ S
  have eq := X.simple.eq (Eval.simple_pair (simple_fst Y.simple) (Eval.simple_pair r.simple
    (Eval.simple_pair χ.simple (Eval.simple_pair H S.simple))))
  exact (pass.conj (sz.strict.conj
    (select.conj (SigmaOne.matrix eq).strict))).ex.ex.ex.ex.ex

theorem full_unique (m : Full D Rs V C z n G X) (n' : Full D Rs V C z n G Y) : X = Y := by
  obtain ⟨_, _, _, _, _, a, g, t, rfl⟩ := m
  obtain ⟨_, _, _, _, _, b, v, f, rfl⟩ := n'
  obtain ⟨rfl, rfl⟩ := p.proposal.unique _ _ _ _ _ _ _ a b
  obtain ⟨rfl, rfl⟩ := g.unique p.names p.scale v
  rw [(select_total D p.names p.scale p.programs g z).unique t f]

theorem finish (m : C z n G Y u) :
    ∃ r χ S, Sized h E T (keyData n G Y u) r χ ∧
      Select D Rs V z (keyData n G Y u) χ S ∧
      Full D Rs V C z n G (content (fst Y) r χ (keyData n G Y u) S) := by
  obtain ⟨_, _, _, _, rfl, _⟩ := p.proposal.sound _ _ _ _ _ m
  obtain ⟨r, χ, t⟩ := p.size m
  obtain ⟨S, f, _⟩ := select_total D p.names p.scale p.programs t z
  exact ⟨r, χ, S, t, f, _, u, r, χ, S, m, t, f, rfl⟩

end Setup

structure Program (D : Machine h l E T Rq U) (Rs : Operation β) (V : Display β)
    (P : Single.Instruction β) (C A : Single.Checked β) : Prop extends Setup D Rs V P C where
  validate : Single.Certificate (Full D Rs V C) A

theorem program_exists (D : Machine h l E T Rq U) (e : Presentation E) (s : RegularScale β T)
    (pg : Programs h Rq Rs V) (p : Single.Strict P) : ∃ C A, Program D Rs V P C A := by
  obtain ⟨C, c⟩ := setup_exists D e s pg p
  obtain ⟨A, b⟩ := Single.certificate h l e c.full_strict
  exact ⟨C, A, c, b⟩

namespace Program
variable (p : Program D Rs V P C A)
include p

theorem install (v : Full D Rs V C z n G X) :
    ∃ w, Single.Installed A z n G (Eval.pair X w) := by
  obtain ⟨Y, w, j⟩ := p.validate.total z n G ⟨X, v⟩
  obtain rfl := p.full_unique v (p.validate.sound _ _ _ _ _ j)
  exact ⟨w, Single.installed_pair.mpr j⟩

theorem step (z : Obj β) (v : Names h l n G) :
    (∃ X, Single.Installed A z n G X) ↔ ∃ B, P z n G B ∧ Prepared B := by
  constructor
  · rintro ⟨_, _, _, _, b⟩
    obtain ⟨_, _, _, _, _, m, _⟩ := p.validate.sound _ _ _ _ _ b
    obtain ⟨B, _, _, _, _, _, a, ok, _⟩ := p.proposal.sound _ _ _ _ _ m
    exact ⟨B, a, ok⟩
  · rintro ⟨B, g, ok⟩
    obtain ⟨Y, u, m⟩ := p.proposal.total z n G
      (ready_exists h l p.names p.scale p.programs D.live_map v g ok)
    obtain ⟨_, _, _, _, _, f⟩ := p.finish m
    obtain ⟨_, i⟩ := p.install f
    exact ⟨_, i⟩

theorem decode (v : Single.Installed A z n G (record B r χ H S w)) :
    ∃ a b g u, H = keyData n G (data B a b g) u ∧ C z n G (data B a b g) u ∧
      Sized h E T H r χ ∧ Select D Rs V z H χ S := by
  obtain ⟨Y, u, _, _, _, m, sz, t, eq⟩ := p.validate.sound _ _ _ _ _ (Single.installed_pair.mp v)
  obtain ⟨B', a, b, g, rfl, _⟩ := p.proposal.sound _ _ _ _ _ m
  obtain ⟨ee, rfl, rfl, rfl, rfl⟩ := content_inj.mp eq
  rw [data, fst_pair] at ee
  subst B'
  exact ⟨a, b, g, u, rfl, m, sz, t⟩

theorem shape (v : Single.Installed A z n G X) :
    ∃ B r χ H S w, X = record B r χ H S w ∧ P z n G B ∧ Prepared B ∧ Cut (d β) r ∧
    (theta β ≤ d β → r = zeroObj h) ∧ Cut (projectum β) χ ∧ Mem (fst B) χ ∧
    (d β < theta β → Graph (d β) T r χ) := by
  obtain ⟨Y, w, rfl, q⟩ := v
  obtain ⟨Z, u, r, χ, S, m, sz, _, rfl⟩ := p.validate.sound _ _ _ _ _ q
  obtain ⟨B, a, b, g, rfl, _, inst, ok, _⟩ := p.proposal.sound _ _ _ _ _ m
  obtain ⟨hr, t, f, pb, _⟩ := sz.facts p.scale
  rw [prep_key] at pb
  exact ⟨B, r, χ, _, S, w, by rw [data, fst_pair]; rfl, inst, ok, hr, t, above_cut p.scale sz, pb, f⟩

theorem increasing {B' r' χ' H' S' w' : Obj β}
    (v : Single.Installed A z n G (record B r χ H S w))
    (prior : Single.Prior E G j (record B' r' χ' H' S' w'))
    (hr' : Cut (d β) r') (f : theta β ≤ d β → r' = zeroObj h) : Mem r' r ∨ r' = r := by
  obtain ⟨_, _, _, _, rfl, c, sz, _⟩ := p.decode v
  exact p.above c sz prior record_fields.1 hr' f

end Program

end

end OrdinalRecursion.Batch
