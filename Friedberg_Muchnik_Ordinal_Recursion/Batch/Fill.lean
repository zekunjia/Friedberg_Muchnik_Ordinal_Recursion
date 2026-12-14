module

public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Charge
public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Ranks
public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Response

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L : ObjRel4 β} {O : ObjRel4 β} {P : ObjRel4 β} {C A : ObjRel5 β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

open OrderType Issue Issue.Engine
variable {D : Machine h l E T Rq U} {q v s : Obj β} {η ξ μ : Ordinal.{u}}

theorem pair_index (h : IsSuccLimit β) (ha : Cut η a) (hb : Cut ξ b)
    (he : η < projectum β) (hx : ξ < projectum β) :
    ∃ i, Cut (Pairing.code η ξ) i ∧ Reads (projectum β) i a b := by
  obtain ⟨u, hu, rfl⟩ := (cut_iff h (he.le.trans (projectum_le h)) _).mp ha
  obtain ⟨v, hv, rfl⟩ := (cut_iff h (hx.le.trans (projectum_le h)) _).mp hb
  have lt := code_lt_rectangle hu hv
  have hp := code_lt_projectum h (hu.trans he) (hv.trans hx)
  exact ⟨point h (hp.trans_le (projectum_le h)), (cut_point h _).mpr lt,
    (reads_point h _ _ _).mpr ⟨hp, rfl⟩⟩

theorem exists_charge (pg : Programs h Rq Rs V) (ok : Prepared (prep H))
    (hr : Cut (projectumCof β) r) (hj : Mem j (fst (prep H))) (rq : Rq (prep H) j r i W)
    (mw : Mem y W) (bl : Block D Rs V z H r i W χ t y)
    (still : ∀ X, D.Lives z i t X → Mem y X)
    (bn : ∀ k, Mem k (fst (prep H)) → ∀ t X Y, Rs (prep H) k r i X → D.Lives z i t Y →
      ¬LongEnough (meet (meet W X) Y) χ →
      ∀ y v, OrderType.Index (meet (meet W X) Y) y v → Cut ξ v)
    (sub : (protect H).val ⊆ η.toZFSet) :
    ∃ k t v, Mem k (fst (prep H)) ∧ Cut (succ (sigmaOneCof β)) t ∧ Cut (max ξ η) v ∧
      Charge D Rs V z (prep H) r i W k t v y := by
  rcases bl with ⟨_, k, X, hk, vis, v, hv, ix⟩ | ⟨k, hk, X, Y, rs, live, bad, mx⟩
  · exact ⟨k, point h (l.1.trans (l.proper h)), v, hk, (cut_point h _).mpr (lt_succ _),
      toZFSet_subset_toZFSet_iff.mpr (le_max_right _ _) (sub hv), .inl ⟨rfl, X, vis, ix⟩⟩
  · have below : Below (meet (meet W X) Y) := Single.below_domain h l le_rfl
      fun a m => (pg.requests _ _ _ _ _ ok hj hr rq).2 a (mem_meet.mp (mem_meet.mp m).1).1
    have mem := mem_meet.mpr ⟨mem_meet.mpr ⟨mw, mx⟩, still Y live⟩
    obtain ⟨v, idx, _⟩ := index_total h l below mem
    exact ⟨k, t, v, hk, toZFSet_subset_toZFSet_iff.mpr (le_succ _) (D.live_map.time _ _ _ _ live),
      toZFSet_subset_toZFSet_iff.mpr (le_max_left _ _) (bn k hk _ _ _ rs live bad y v idx),
      .inr ⟨X, Y, rs, live, idx⟩⟩

theorem free_position (e : Presentation E) (scale : RegularScale β T) (pg : Programs h Rq Rs V)
    (fix : Fixed D Rs V C A z) (gen : Genuine h l E C A z H)
    (sz : Sized h E T H r χ) (hj : Mem j (fst (prep H))) (rq : Rq (prep H) j r i W)
    (res : D.Result (Eval.pair i z) s q F) (eq : token q = Eval.pair H j)
    (cnt : High.field 1 q = χ) (req : High.field 4 q = W)
    (inj : InjectionTable (High.field 1 q) (batch h l F) F) :
    ∃ u y, Mem u χ ∧ RowAt F u y ∧ ∀ t, Cut (sigmaOneCof β) t → ¬Cause D Rs V z H j y t := by
  by_contra! blocked
  have ok := sz.choose_spec.2.1
  obtain ⟨hr, _, _, cap, pr, o, ho, rfl⟩ := sz.facts scale
  have hp := scale.native.maps o ho
  have mc := scale.cardinal o ho
  have hw := (le_max_right _ _).trans (scale.lower o ho).le
  have hc : sigmaOneCof β < T o := lt_of_le_of_lt
    ((le_max_left _ _).trans (le_max_left _ _)) (scale.lower o ho)
  obtain ⟨η, he, shape⟩ := (cut_iff h mc.1.le _).mp cap
  obtain ⟨γ, hg, sh⟩ := (cut_iff h mc.1.le _).mp pr
  obtain ⟨ξ, hx, bn⟩ := rank_bound D pg z r i W hp mc hw (scale.regular _ ho) hc he shape ok hr
  have lt := code_lt_cardinal h mc hw he ((mc.isSuccLimit h hw).succ_lt hc)
  have lt' := max_lt hx hg
  apply Single.no_short_listing h l (code_lt_cardinal h mc hw lt lt') hp mc
    (charged_native D pg z (prep H) r i W F) (charged_unique pg ok hr res)
  intro u hu
  obtain ⟨y, m, row⟩ := inj.1 _ (show Mem u (High.field 1 q) by rw [cnt]; exact hu)
  obtain ⟨t, _, cause, still⟩ := least_cause fix gen res eq m (blocked u y hu row)
  have bl := (cause_iff D e scale pg sz hj rq).mp cause
  obtain ⟨X, v, _⟩ := D.values (Eval.pair i z) s (D.starts_info res.1).1
  have mw := (mem_meet.mp (D.batch_pool res v m).2.1).1
  rw [req] at mw
  have sub : (protect H).val ⊆ γ.toZFSet := by rw [sh]; exact fun _ m => m
  obtain ⟨k, t', v', hk, ht, hv, ch⟩ := exists_charge pg ok hr hj rq mw bl still bn sub
  rw [shape] at hk
  obtain ⟨w, cw, rd⟩ := pair_index h hk ht (he.trans hp)
    (((mc.isSuccLimit h hw).succ_lt hc).trans hp)
  obtain ⟨a, ca, rd'⟩ := pair_index h cw hv (lt.trans hp) (lt'.trans hp)
  exact ⟨a, ca, w, k, t', v', y, by rw [shape]; exact hk, rd', rd, ch, row⟩

theorem Respond.acts (e : Presentation E) (scale : RegularScale β T) (pg : Programs h Rq Rs V)
    (fix : Fixed D Rs V C A z) (gen : Genuine h l E C A z H)
    (sz : Sized h E T H r χ) (sel : Select D Rs V z H χ S)
    (hj : Mem j (fst (prep H))) (rq : Rq (prep H) j r i W)
    (resp : Respond D z (record B r χ H S w) j Y) (large : Large h l D.Lives T z i r W) :
    Y ≠ zeroObj h := by
  obtain ⟨s, q, F, res, tok, cnt, req, bd⟩ := result_for D z sz hj rq e
  obtain ⟨X, v, _⟩ := D.values (Eval.pair i z) s (D.starts_info res.1).1
  have eligible : Eligible h l (κ := projectum β)
      (meet (High.field 4 q) (High.field 1 X)) (High.field 2 q) := by
    rw [Eligible, ite_eq_right (lt_irrefl _), bd, req]
    exact large_here scale sz large ⟨X, v, rfl⟩
  obtain ⟨u, y, hu, row, no⟩ := free_position e scale pg fix gen sz hj rq res tok cnt req
    (D.result_injection res v eligible)
  have giv := (gives_iff e scale pg res tok).mpr row
  have hit := (sel.iff e scale pg sz hj rq giv hu).mpr no
  have my := (resp y).mpr ⟨i, u, sel.row_of_gives scale sz hit giv⟩
  rintro rfl
  change y.val ∈ (0 : Ordinal.{u}).toZFSet at my
  rw [toZFSet_zero] at my
  exact notMem_empty _ my

end

end OrdinalRecursion.Batch
