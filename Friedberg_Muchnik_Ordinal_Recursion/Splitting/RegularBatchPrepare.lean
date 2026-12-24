module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularBatchBounds
import Mathlib.Tactic.FinCases
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Box
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowSelect

@[expose] public section

namespace OrdinalRecursion.Splitting.RegularBatch

open Ordinal Order High Eval Batch

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  {E U : Obj β → Obj β → Prop} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L P F : ObjRel4 β} {z n G B a b x t W j i k Q X Y R w S K r : Obj β}
  {T : Ordinal.{u} → Ordinal.{u}}
  {Q₀ : ObjRel3 β}

def Active (h : IsSuccLimit β) (Rq : ObjRel5 β) (B j : Obj β) :=
  ∃ i W, Rq B j (zeroObj h) i W

theorem active_native (p : Programs h Rq Rs V) : Native2 Mem (Active h Rq) := by
  have c := @Term.coord (Obj β) 2
  exact (p.request.apply (c 0).lift.lift (c 1).lift.lift (.param (zeroObj h))
    (Term.last (v := coords (α := Obj β) 2)).lift .last).ex.ex

def Proposal (h : IsSuccLimit β) (Rq Rs : ObjRel5 β) (L P : ObjRel4 β)
    (Q₀ : ObjRel3 β) (z n G Y : Obj β) :=
  ∃ B D a S, Y = triple B a S ∧ D = fst B ∧ P z n G B ∧ Prepared B ∧
    Enough h Rq Rs L z B a ∧ Approximates.Table Q₀ B D S

theorem proposal_strict (l : sigmaOneCof β < projectum β)
    (p : Programs h Rq Rs V) (m : Single.Live h (projectum β) L)
    (v : Approximates (Active h Rq) Q₀) (q : Single.Strict P) :
    SigmaTwo Mem (coords 4) (fun w => Proposal h Rq Rs L P Q₀ (w 0) (w 1) (w 2) (w 3)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have c := @Term.coord (Obj β) 4
  have z := (c 0).lift.lift.lift.lift
  have n := (c 1).lift.lift.lift.lift
  have G := (c 2).lift.lift.lift.lift
  have B := (Term.last (v := coords (α := Obj β) 4)).lift.lift.lift
  have D := (Term.last (v := Bind (coords (α := Obj β) 4))).lift.lift
  have a := (Term.last (v := Bind (Bind (coords (α := Obj β) 4)))).lift
  have S := Term.last (v := Bind (Bind (Bind (coords (α := Obj β) 4))))
  have eq := (c 3).lift.lift.lift.lift.simple.eq (simple_triple B.simple a.simple S.simple)
  have fstB := simple_fst B.simple
  have ds := D.simple.eq fstB
  have inst : SigmaTwo Mem (Bind (Bind (Bind (Bind (coords 4)))))
      (fun w => P (w.1.1.1.1 0) (w.1.1.1.1 1) (w.1.1.1.1 2) w.1.1.1.2) := by
    refine q.strict.subst (f := fun w : ((((Fin 4 → Obj β) × Obj β) × Obj β) × Obj β) × Obj β =>
      ![w.1.1.1.1 0, w.1.1.1.1 1, w.1.1.1.1 2, w.1.1.1.2]) ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact z
    · exact n
    · exact G
    · exact B
  have b := (B.simple.eq (simple_pair fstB (simple_snd B.simple))).conj
    (Long.simple_cut h ((width_le h).trans (projectum_le h)) fstB)
  have f := (SigmaTwo.rejection ((enough_reject p m).apply z B a)).congr fun _ => not_not
  have g := (SigmaTwo.rejection (table_reject h l v B D S)).congr fun _ => not_not
  exact ((SigmaOne.matrix eq).strict.conj ((SigmaOne.matrix ds).strict.conj (inst.conj
    ((SigmaOne.matrix b).strict.conj (f.conj g))))).ex.ex.ex.ex

structure Plan (h : IsSuccLimit β) (Rq Rs : ObjRel5 β) (L P F : ObjRel4 β) : Prop where
  reject : Native4 Mem (fun z n G w => ¬ F z n G w)
  single : ∀ z n G w u, F z n G w → F z n G u → w = u
  step : ∀ z n G, (∃ w, F z n G w) ↔ ∃ B, P z n G B ∧ Prepared B
  valid : ∀ z n G w, F z n G w → P z n G (fst (fst w)) ∧ Prepared (fst (fst w)) ∧
    Enough h Rq Rs L z (fst (fst w)) (field 1 (fst w)) ∧
    ∀ j, Mem j (fst (fst (fst w))) →
      (Approximates.Hit (tripleTail (fst w)) j ↔ Active h Rq (fst (fst w)) j)

theorem plan_exists (l : sigmaOneCof β < projectum β) (hd : projectumCof β = projectum β)
    (p : Programs h Rq Rs V) (m : Single.Live h (projectum β) L) (q : Single.Strict P) :
    ∃ F, Plan h Rq Rs L P F := by
  obtain ⟨Q₀, v⟩ := native_stages h (active_native p)
  let R x y := Proposal h Rq Rs L P Q₀ (fst x) (field 1 x) (tripleTail x) y
  have t : StrictGraph Mem R := by
    have c := @Term.coord (Obj β) 2
    refine (proposal_strict l p m v q).subst_simple (f := fun w : Fin 2 → Obj β =>
      ![fst (w 0), field 1 (w 0), tripleTail (w 0), w 1]) ?_
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact simple_fst (c 0).simple
    · exact simple_field 1 (c 0).simple
    · exact simple_snd (simple_snd (c 0).simple)
    · exact (c 1).simple
  obtain ⟨W, r, d, s⟩ := strict_select h t
  have eq (z n G Y) : R (triple z n G) Y ↔ Proposal h Rq Rs L P Q₀ z n G Y := by
    simp only [R, triple, tripleTail, field, fst_pair, snd_pair]
  refine ⟨fun z n G w => W (triple z n G) w, ?_, ?_, ?_, ?_⟩
  · have c := @Term.coord (Obj β) 4
    exact r.on_simple (simple_triple (c 0).simple (c 1).simple (c 2).simple) (c 3).simple
  · intro z n G w u a b
    exact (s _ ⟨_, d _ _ a⟩).unique a b
  · intro z n G
    constructor
    · rintro ⟨w, g⟩
      obtain ⟨B, _, _, _, _, _, f, b, _⟩ := (eq z n G _).mp (d _ _ g)
      exact ⟨B, f, b⟩
    · rintro ⟨B, f, b⟩
      obtain ⟨a, g⟩ := enough_exists l hd p m b z
      have small : Small (fst B) := by
        obtain ⟨δ, y, u⟩ := (cut_iff h (projectum_le h) _).mp (b.cut h)
        rw [u]
        have b₀ := y.trans_le (projectum_le h)
        obtain ⟨H, k⟩ := (InternalTarget.refl h b₀).table h b₀ b₀
        exact ⟨_, H, (cut_point h _).mpr y, k⟩
      obtain ⟨S, e⟩ := small.table h l v B
      exact (s _ ⟨_, (eq z n G _).mpr ⟨B, fst B, a, S, rfl, rfl, f, b, g, e⟩⟩).exists
  · intro z n G w e
    obtain ⟨B, _, a, S, u, rfl, f, b, g, k⟩ := (eq z n G _).mp (d _ _ e)
    simp only [u, triple, tripleTail, field, fst_pair, snd_pair]
    exact ⟨f, b, g, fun _ => v.covered_iff k⟩

end OrdinalRecursion.Splitting.RegularBatch
