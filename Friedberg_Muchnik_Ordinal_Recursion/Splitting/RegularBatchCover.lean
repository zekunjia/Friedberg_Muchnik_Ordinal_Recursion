module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularBatchResponse
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularBatchSpec

@[expose] public section

namespace OrdinalRecursion.Splitting.RegularBatch

open Ordinal Order High Eval Batch

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  {E U : Obj β → Obj β → Prop} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L P F : ObjRel4 β} {z n G B a b x t W j i k Q X Y R w S K r : Obj β}
  {T : Ordinal.{u} → Ordinal.{u}}

theorem Names.prior (e : Presentation E) (v : Names h l n G)
    (p : Single.Prior E G j X) : Mem j n ∧ ∀ Y, Single.Prior E G j Y → X = Y := by
  obtain ⟨k, a, b⟩ := p
  refine ⟨(v.2.1.row a).1, ?_⟩
  rintro Y ⟨k', u, t⟩
  obtain rfl := v.2.2.2 _ _ _ a u
  exact e.list.single _ _ _ b t

theorem slot_bound (e : Presentation E) (hd : projectumCof β = projectum β) (v : Names h l n G) :
    ∃ a < projectum β, ∀ m X, Single.Prior E G m X → Valid X →
      Cut a (fst (fst (fst X))) := by
  let R := fun m y => ∃ X, Single.Prior E G m X ∧ y = fst (fst (fst X))
  have r : Native2 Mem R := by
    have t := @Term.coord (Obj β) 2
    exact ((Single.prior_native e).apply (.param G) (t 0).lift Term.last).conj
      (.matrix ((t 1).lift.simple.eq (simple_fst (simple_fst (simple_fst Term.last.simple)))))
      |>.ex
  obtain ⟨δ, d, eq⟩ := mem_toZFSet_iff.mp v.1
  obtain ⟨a, b, f⟩ := regular_partial_bound h hd (d.trans_le (kappa_spec h).1) r (by
    rintro m _ _ _ _ _ ⟨X, p, rfl⟩ ⟨Y, q, rfl⟩
    rw [(v.prior e p).2 _ q])
  refine ⟨a, b, fun m X p g => f _ _ ?_ (g.1.cut h) ⟨X, p, rfl⟩⟩
  unfold Cut
  rw [eq]
  exact (v.prior e p).1

variable (D : Machine h l E U) {y : Obj β}

def Lost (Rq : ObjRel5 β) (z G x y : Obj β) :=
  ∃ X Y, Single.Prior E G (fst x) X ∧ Valid X ∧ Mem (snd x) (fst (fst (fst X))) ∧
    Respond D Rq z X (snd x) Y ∧ Mem y Y

theorem lost_native (p : Programs h Rq Rs V) (z G : Obj β) : Native2 Mem (Lost D Rq z G) := by
  have q := @Term.coord (Obj β) 2
  have m := simple_fst (q 0).lift.lift.simple
  have j := simple_snd (q 0).lift.lift.simple
  have X := (Term.last (v := coords (α := Obj β) 2)).lift.simple
  have prior := (Single.prior_native D.names).on_simple (Term.param G).simple m X
  have valid := bounded_valid h X
  have mem := j.mem (simple_fst (simple_fst (simple_fst X)))
  have resp := (respond_native D p).on_simple (Term.param z).simple X j Term.last.simple
  exact (prior.conj ((SigmaOne.matrix valid).conj ((SigmaOne.matrix mem).conj
    (resp.conj (.matrix (.mem (q 1).lift.lift .last)))))).ex.ex

theorem lost_single (p : Programs h Rq Rs V) (v : Names h l n G) (z : Obj β) :
    Regular.Functional (Lost D Rq z G) := by
  rintro x y y' ⟨X, _, a, g, m, ⟨i, W, R, r, d, rfl⟩, e⟩
    ⟨X', _, a', _, _, ⟨i', W', R', r', d', rfl⟩, e'⟩
  obtain rfl := (v.prior D.names a).2 _ a'
  obtain ⟨rfl, rfl⟩ := p.request_unique _ _ _ _ _ _ _ g.1 m g.2 r r'
  obtain rfl := (D.reply_total _ _).unique d d'
  obtain ⟨_, _, _, _, _, hit⟩ := D.reply_info d
  exact D.hit_single ((hit y).mp e) ((hit y').mp e')

theorem lost_bound (p : Programs h Rq Rs V) (hd : projectumCof β = projectum β)
    (v : Names h l n G) (z : Obj β) :
    ∃ a < projectum β, ∀ m X j Y y, Single.Prior E G m X → Valid X →
      Mem j (fst (fst (fst X))) → Respond D Rq z X j Y → Mem y Y → Cut a y := by
  obtain ⟨γ, g, eq⟩ := mem_toZFSet_iff.mp v.1
  obtain ⟨ρ, r, f⟩ := slot_bound D.names hd v
  have cl : ClosedPairs (projectum β) := fun _ _ => Pairing.code_lt_projectum h
  obtain ⟨δ, d, t, u⟩ := cl.above
    ((omega0_le_of_isSuccLimit (sigmaOneCof_limit h)).trans_lt l)
    (max_lt (g.trans_le (kappa_spec h).1) r)
  obtain ⟨a, b, m⟩ := Regular.small_bound h hd d t (lost_native D p z G) (lost_single D p v z)
  have small {α : Ordinal.{u}} {y : Obj β} (r : α < δ) (c : Cut α y) : y.val ∈ S δ := by
    obtain ⟨j, v, h⟩ := mem_toZFSet_iff.mp c
    rw [← h]
    exact (toZFSet_mem_S t).mpr (v.trans r)
  refine ⟨a, b, fun k X j Y y e q w c z' => m (pair k j) y ?_ (reply_below D c z') ?_⟩
  · have a : Cut γ k := by unfold Cut; rw [eq]; exact (v.prior D.names e).1
    exact pair_mem_S (small ((le_max_left _ _).trans_lt u) a)
      (small ((le_max_right _ _).trans_lt u) ((f _ _ e q).of_mem w))
  · rw [Lost, fst_pair, snd_pair]
    exact ⟨X, Y, e, q, w, c, z'⟩

theorem history_cover (p : Programs h Rq Rs V) (hd : projectumCof β = projectum β)
    (v : Names h l n G) (z i : Obj β) {O : Obj β → Prop} (native : Native1 Mem O)
    (hist : ∀ y, O y → y = oneObj h ∨
      ∃ t X, Single.Prior E G t X ∧ Valid X ∧ Missing D Rq z X i y) : Cover O := by
  obtain ⟨a, b, m⟩ := lost_bound D p hd v z
  let δ := max a (Order.succ (Order.succ 0))
  have f : δ < projectum β :=
    max_lt b ((projectum_limit h).succ_lt ((projectum_limit h).succ_lt (projectum_limit h).pos))
  have below (y) (q : O y) : Cut δ y := by
    rcases hist _ q with rfl | ⟨_, _, r, v, _, _, _, u, _, c, e⟩
    · exact (cut_point h _).mpr ((lt_succ _).trans_le (le_max_right _ _))
    · exact toZFSet_subset_toZFSet_iff.mpr (le_max_left _ _) (m _ _ _ _ _ r v u c e)
  refine ⟨δ, f, fun k y => k = y ∧ O y,
    (SigmaOne.matrix (.eq (.coord 0) (.coord 1))).conj (native.apply (.coord 1)), ?_, ?_, ?_⟩
  · rintro _ _ ⟨rfl, q⟩
    exact below _ q
  · exact fun _ _ _ p q => p.1.symm.trans q.1
  · exact fun y => ⟨fun q => ⟨y, rfl, q⟩, fun e => e.choose_spec.2⟩

theorem environment (p : Programs h Rq Rs V) (hd : projectumCof β = projectum β) :
    Environment h l D.Lives (Previous D Rq) := by
  have native := previous_native D p
  refine ⟨D.live, native, ?_, ?_⟩
  · exact fun z _ G i v => history_cover D p hd v z i
      (native.apply (.param z) (.param G) (.param i) (.coord 0)) (fun _ q => q)
  · rintro _ _ _ _ (rfl | ⟨_, _, _, _, _, _, _, _, _, g, u⟩)
    · exact (cut_point h _).mpr ((projectum_limit h).succ_lt (projectum_limit h).pos)
    · exact reply_below D g u

end OrdinalRecursion.Splitting.RegularBatch
