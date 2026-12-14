module

public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Fixed
public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Response

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L : ObjRel4 β} {O : ObjRel4 β} {P : ObjRel4 β} {C A : ObjRel5 β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

open Issue Issue.Engine
variable {D : Machine h l E T Rq U} {q : Obj β}

theorem Gives.info (e : Presentation E) (s : RegularScale β T)
    (sz : Sized h E T H r χ) (m : Gives D (Eval.pair i z) H j u y) :
    Mem j (fst (prep H)) ∧ Mem u χ ∧ ∃ W, Rq (prep H) j r i W := by
  obtain ⟨_, q, a, tok⟩ := m
  obtain ⟨_, _, v, hj, b, cnt, _⟩ := token_info s (D.starts_info a.1).2 tok
  obtain ⟨rfl, rfl⟩ := v.unique e s sz
  rw [a.2.1, fst_pair] at b
  exact ⟨hj, cnt ▸ a.2.2.1, _, b⟩

namespace Program

variable (p : Program D Rs V P C A)
include p

theorem omitted_iff (m : Single.Installed A z n G X) :
    Omitted Rq (Respond D z) X i y ↔ ∃ j u, Raw D (Eval.pair i z) X j u y := by
  obtain ⟨B, r, χ, H, S, w, rfl, _⟩ := p.shape m
  obtain ⟨a, b, g, u, rfl, c, sz, sel⟩ := p.decode m
  have eq := @prep_key β n G B a b u g
  constructor
  · rintro ⟨_, _, _, _, _, _, j, W, Y, ee, _, rq, resp, my⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := record_inj.mp ee
    obtain ⟨i', u', v⟩ := (resp y).mp my
    have giv := (raw_record.mp v).2.2.2.2
    rw [← eq] at rq
    obtain rfl := (fst_pair i' z).symm.trans (giv.side p.names p.scale p.programs sz rq)
    exact ⟨j, u', v⟩
  · rintro ⟨j, u', v⟩
    have giv := (raw_record.mp v).2.2.2.2
    obtain ⟨hj, _, W, rq⟩ := giv.info p.names p.scale sz
    obtain ⟨Y, resp, _⟩ := response_exists (B := B) (w := w) p.names p.scale p.programs sz sel hj rq
    rw [eq] at hj rq
    exact ⟨_, _, _, _, _, _, j, W, Y, rfl, hj, rq, resp, (resp y).mpr ⟨i, u', v⟩⟩

theorem earlier (m : Single.Reached h l E A z n G) :
    Previous D z G i y ↔ y = oneObj h ∨ ∃ k X,
      Single.Prior E G k X ∧ Omitted Rq (Respond D z) X i y := by
  obtain ⟨hn, pass⟩ := m
  obtain ⟨δ, hδ, rfl⟩ := (cut_iff h ((kappa_spec h).1.trans (projectum_le h)) _).mp hn
  have prev : ∀ k X, Single.Prior E G k X → ∃ J, Single.Installed A z k J X := by
    intro k X prior
    have a := ((Single.prior_iff h l (Single.installed_rule h p.names p.validate z)
      hδ pass).mp prior).2
    obtain ⟨J, _, v⟩ := (Single.occurs_iff h l p.names).mp a
    exact ⟨J, v⟩
  unfold Previous
  apply or_congr_right
  constructor
  · rintro ⟨k, X, j, u, a, v⟩
    obtain ⟨_, m⟩ := prev k X a
    exact ⟨k, X, a, (p.omitted_iff m).mpr ⟨j, u, v⟩⟩
  · rintro ⟨k, X, a, b⟩
    obtain ⟨_, m⟩ := prev k X a
    obtain ⟨j, u, v⟩ := (p.omitted_iff m).mp b
    exact ⟨k, X, j, u, a, v⟩

theorem from_genuine (v : Gives D (Eval.pair i z) H j u y)
    (a : Genuine h l E C A z H) (free : ∀ t, Cut (sigmaOneCof β) t → ¬Cause D Rs V z H j y t) :
    ∃ n X, RecordRule.Record (projectumObj h l) E (Single.Installed A z) n X ∧
      Omitted Rq (Respond D z) X i y := by
  have eq := a.1
  have c := a.2.2
  have reach := a.2.1
  rw [eq] at v free
  obtain ⟨r, χ, S, sz, sel, full⟩ := p.finish c
  obtain ⟨w, m⟩ := p.install full
  obtain ⟨hj, hu, W, rq⟩ := v.info p.names p.scale sz
  have row := (sel.iff p.names p.scale p.programs sz hj rq v hu).mpr free
  exact ⟨_, _, (Single.occurs_iff h l p.names).mpr ⟨_, reach, m⟩,
    (p.omitted_iff m).mpr ⟨j, u, sel.row_of_gives p.scale sz row v⟩⟩

theorem account (fix : Fixed D Rs V C A z) (i : Obj β) (hy : Cut (projectum β) y) :
    ¬D.A z i y ↔ y = oneObj h ∨ ∃ n X,
      RecordRule.Record (projectumObj h l) E (Single.Installed A z) n X ∧
        Omitted Rq (Respond D z) X i y := by
  rw [D.A_account z i hy]
  apply or_congr_right
  constructor
  · rintro ⟨t, q, F, r, m, no⟩
    obtain ⟨H, j, tok⟩ : ∃ H j, token q = Eval.pair H j := by
      obtain ⟨H, j, _, _, _, _, _, _, _, _, _, _, rfl⟩ := (D.starts_info r.1).2
      exact ⟨H, j, (fields _ _ _ _ _ _).2.2.2.2.2⟩
    rw [tok] at no
    obtain ⟨g, free⟩ := fix.never.mp no
    obtain ⟨u, v⟩ := (D.batch_iff r).mp m
    exact p.from_genuine ⟨t, q, v, tok⟩ g free
  · rintro ⟨n, X, atStep, a⟩
    obtain ⟨G, reach, m⟩ := (Single.occurs_iff h l p.names).mp atStep
    obtain ⟨_, _, _, _, _, _, rfl, _⟩ := p.shape m
    obtain ⟨_, _, _, _, rfl, c, _, sel⟩ := p.decode m
    obtain ⟨j, u, v⟩ := (p.omitted_iff m).mp a
    obtain ⟨_, _, _, row, giv⟩ := raw_record.mp v
    obtain ⟨t, q, ass, tok⟩ := giv
    obtain ⟨F, r⟩ := D.result_total ass.1 ass.2.1
    refine ⟨t, q, F, r, (D.batch_iff r).mpr ⟨u, ass⟩, ?_⟩
    rw [tok, fix.never]
    exact ⟨genuine_key.mpr ⟨reach, c⟩, fun b hb a =>
      (sel.unpack.mp row).2.2.2 ⟨i, y, b, ⟨t, q, ass, tok⟩, hb, a⟩⟩

end Program

end

end OrdinalRecursion.Batch
