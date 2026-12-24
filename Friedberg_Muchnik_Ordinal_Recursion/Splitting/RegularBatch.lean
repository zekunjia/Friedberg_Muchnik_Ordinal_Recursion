module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularBatchAnswer
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularBatchCover

@[expose] public section

namespace OrdinalRecursion.Splitting.RegularBatch

open Ordinal Order High Eval Batch

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  {E U : Obj β → Obj β → Prop} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L P F : ObjRel4 β} {z n G B a b x t W j i k Q X Y R w S K r : Obj β}
  {T : Ordinal.{u} → Ordinal.{u}}

theorem solution (D : Machine h l E U) (p : Programs h Rq Rs V)
    (c : Plan h Rq Rs D.Lives P F) (fix : ∀ x, U z x ↔ ¬ Genuine h l E Rq F z x)
    (hd : projectumCof β = projectum β) (T : Ordinal.{u} → Ordinal.{u}) :
    Solution h l E T Rq Rs V D.Lives (Previous D Rq) P z
      (D.Oracle z) (Installed h F z) (Respond D Rq z) := by
  refine ⟨environment D p hd, c.rejection.apply (.param z) (.coord 0) (.coord 1) (.coord 2),
    fun _ _ _ _ => c.unique, c.rule D.names z, fun n G _ => c.install_iff z n G,
    fun _ _ _ => c.shape hd T, ?_, ?_, ?_, D.oracle_native z, fun _ _ v => v.1,
    account D p c fix⟩
  · intro n G B r χ K S w m j B' r' χ' K' S' w' _ _ f
    exact .inr ((f ((theta_le h (names h)).trans hd.ge)).trans (unpack m).2.2.1.symm)
  · intro n G B r χ K S w j i W v g
    exact answer D p c fix hd ⟨v, g⟩
  · intro n G i y v g
    exact earlier D c ⟨v, g⟩

theorem uniform (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (hd : projectumCof β = projectum β) (e : Presentation E)
    (T : Ordinal.{u} → Ordinal.{u}) (pg : Programs h Rq Rs V) :
    ∃ L O, Environment h l L O ∧ ∀ P, Single.Strict P →
      ∃ z A M J, Solution h l E T Rq Rs V L O P z A M J := by
  have u := universalTable_spec h
  obtain ⟨D⟩ := RegularMatch.engine h l le_rfl e (FixedPoint.native h u)
  refine ⟨D.Lives, Previous D Rq, environment D pg hd, ?_⟩
  intro P p
  obtain ⟨F, c⟩ := plan_exists l hd pg D.live p
  obtain ⟨z, f⟩ := FixedPoint.fixed h u (c.genuine_reject l e pg)
  exact ⟨z, _, _, _, solution D pg c f hd T⟩

end OrdinalRecursion.Splitting.RegularBatch
