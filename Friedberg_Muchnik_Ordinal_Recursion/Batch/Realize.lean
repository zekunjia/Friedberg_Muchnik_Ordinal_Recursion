module

public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Account
public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Fill

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L : ObjRel4 β} {O : ObjRel4 β} {P : ObjRel4 β} {C A : ObjRel5 β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

variable {D : Machine h l E T Rq U}

namespace Program

variable (p : Program D Rs V P C A)
include p

theorem answer (fix : Fixed D Rs V C A z) (reach : Single.Reached h l E A z n G)
    (m : Single.Installed A z n G (record B r χ H S w))
    (hj : Mem j (fst B)) (rq : Rq B j r i W) :
    (∃! Y, Respond D z (record B r χ H S w) j Y) ∧
    ∀ Y, Respond D z (record B r χ H S w) j Y →
      Answer h l T Rs V D.Lives (Previous D) z G B r χ i W Y := by
  obtain ⟨a, b, g, u, rfl, c, sz, sel⟩ := p.decode m
  obtain ⟨names, _, _, bd, _, ab, bg⟩ := p.valid c
  have gen := genuine_key.mpr ⟨reach, c⟩
  have eq := @prep_key β n G B a b u g
  have hj' := hj
  have rq' := rq
  rw [← eq] at hj' rq'
  refine ⟨response_exists p.names p.scale p.programs sz sel hj' rq', ?_⟩
  intro Y resp
  obtain ⟨sub, small⟩ := resp.small p.names p.scale p.programs sz sel hj' rq'
  refine ⟨sub, small, resp.acts p.names p.scale p.programs fix gen sz sel hj' rq', ?_, ?_⟩
  · intro k X hk rs bad y my mx
    obtain ⟨t, ht, q⟩ := active p.toSetup c sz hj rq hk rs bad mx
    apply resp.nocause sel my _ ht
    refine ⟨r, χ, i, W, sz, rq', .inr ⟨k, ?_, ?_⟩⟩
    · rw [prep_key]; exact hk
    · rw [prep_key]; exact q
  · intro k X y hk vis prior my
    have ix := prior_display p.names p.scale p.programs names bd ab bg prior
    have h0 : Cut (OrdinalRecursion.sigmaOneCof β) (zeroObj h) :=
      (cut_point h h.pos).mpr (sigmaOneCof_limit h).pos
    apply resp.nocause sel my _ h0
    refine ⟨r, χ, i, W, sz, rq', .inl ⟨rfl, ?_⟩⟩
    rw [prep_key, protect_key]
    exact ⟨k, X, hk, vis, ix⟩

theorem solution (fix : Fixed D Rs V C A z) :
    Solution h l E T Rq Rs V D.Lives (Previous D) P z (D.A z)
      (Single.Installed A z) (Respond D z) := by
  exact ⟨environment D p.names p.scale p.programs,
    (Single.installed_rejection h p.validate).apply (.param z) (.coord 0) (.coord 1) (.coord 2),
    fun _ _ _ _ => Single.installed_single p.validate,
    Single.installed_rule h p.names p.validate z, fun _ _ => p.step z, fun _ _ _ => p.shape,
    fun _ _ _ _ _ _ _ _ m _ _ _ _ _ _ _ => p.increasing m,
    fun _ _ _ _ _ _ _ _ _ _ _ hn pass => p.answer fix ⟨hn, pass⟩,
    fun _ _ _ _ hn pass => p.earlier ⟨hn, pass⟩,
    D.A_native z, fun _ _ => D.oracle_below, fun i _ => p.account fix i⟩

end Program

theorem realize (h : IsSuccLimit β) (l : CofBelow β) (e : Presentation E)
    (scale : RegularScale β T) (pg : Programs h Rq Rs V) :
    ∃ L O, Environment h l L O ∧ ∀ P, Single.Strict P →
      ∃ z A M J, Solution h l E T Rq Rs V L O P z A M J := by
  have univ := universalTable_spec h
  obtain ⟨D⟩ := Issue.Engine.exists_engine h l le_rfl (event_family h l e scale pg)
    (FixedPoint.native h univ)
  refine ⟨D.Lives, Previous D, environment D e scale pg, ?_⟩
  intro P inst
  obtain ⟨C, A, p⟩ := program_exists D e scale pg inst
  obtain ⟨z, f⟩ := FixedPoint.fixed h univ p.release_native
  exact ⟨z, _, _, _, p.solution f⟩

end

end OrdinalRecursion.Batch
