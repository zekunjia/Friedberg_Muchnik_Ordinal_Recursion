module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongMachine
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularBatch
public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Realize
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Cuts
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Monotone

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Ordinal Order ZFSet Schedule High Addresses Pairing Batch LowPriority

universe u

variable {β : Ordinal.{u}} {L O : ObjRel4 β} {h : IsSuccLimit β}
  {E : Obj β → Obj β → Prop} {Rq Rs : ObjRel5 β} {T : Ordinal.{u} → Ordinal.{u}}

def singularTests {l : CofBelow β} (d : Batch.Environment h l L O)
    (t : RegularScale β T) : Tests h where
  O := O
  Big := Batch.Large h l L T
  old := d.native
  reject := d.not_large h l t
  mono := by
    intro z i r s U W a b e sub g
    obtain ⟨m, rfl⟩ := of_cut h a
    obtain ⟨n, rfl⟩ := of_cut h b
    exact Long.large_mono h l d.live t
      (e.elim (fun m => ((obj_mem h _ _).mp m).le) (fun m => ((obj_eq h _ _).mp m).le)) sub g
  large := by
    intro z i r k W hk sub C y X m g
    obtain ⟨j, p, rfl⟩ := (cut_iff h (projectum_le h) k).mp hk
    obtain ⟨γ, mc, le, _, rfl⟩ := size_cardinal h l t m
    apply (OrderType.longEnough_iff h l mc.1).mpr
    rw [Long.row_full h l d.live p sub g]
    exact le

def regularTests {l : sigmaOneCof β < projectum β}
    (d : RegularBatch.Environment h l L O) : Tests h where
  O := O
  Big := RegularBatch.Large h l L id
  old := d.native
  reject := RegularBatch.live_not_large h l d.live id
  mono := by
    intro z i r s U W _ _ _ sub g t X e b cb
    obtain ⟨y, p, m⟩ := g _ _ e _ cb
    exact ⟨y, mem_meet.mpr ⟨sub y (mem_meet.mp p).1, (mem_meet.mp p).2⟩, m⟩
  large := by
    intro z i r k W hk sub t X m b cb
    have hp := Matched.proper h l
    have ct := d.live.time _ _ _ _ m
    obtain ⟨j, p, rfl⟩ := (cut_iff h (projectum_le h) k).mp hk
    obtain ⟨u, q, rfl⟩ := (cut_iff h (sigmaOneCof_le h) t).mp ct
    obtain ⟨a, e, rfl⟩ := (cut_iff h (projectum_le h) b).mp cb
    have pm := code_lt_projectum h (q.trans l) p
    have py := code_lt_projectum h pm e
    have px : address u j a < projectum β := code_lt_projectum h py (tag_lt h)
    let b := point h (e.trans hp)
    let t := point h (q.trans_le (sigmaOneCof_le h))
    let k := point h (p.trans hp)
    let x := point h (px.trans hp)
    have pack : Packed h t k b x :=
      ⟨point h (pm.trans hp), (cut_point h _).mpr pm,
        point h (py.trans hp), (cut_point h _).mpr py,
        (reads_point h _ _ _).mpr ⟨pm, rfl⟩, (reads_point h _ _ _).mpr ⟨py, rfl⟩,
        (reads_point h _ _ _).mpr ⟨px, rfl⟩⟩
    have ge : a ≤ address u j a := (right_le _ _).trans (left_le _ _)
    exact ⟨x, mem_meet.mpr ⟨sub x ⟨hk, t, ct, b, cb, pack⟩,
      d.live.layers _ _ _ _ m x t ⟨ct, k, hk, b, cb, pack⟩ (mem_irrefl _)⟩,
      fun n => ge.not_gt ((point_mem h _ _).mp n)⟩

theorem singular_batch (h : IsSuccLimit β) (l : CofBelow β) (s : kappa β < theta β)
    (e : Presentation E) (pg : Programs h Rq Rs (fun _ _ _ => False)) :
    ExistsBatch h l.1 E Rq Rs := by
  obtain ⟨T, t⟩ := l.scale h
  obtain ⟨L, O, d, m⟩ := Batch.realize h l e t pg
  refine ⟨singularTests d t, ?_⟩
  intro P g
  obtain ⟨z, A, M, J, sol⟩ := m P g
  refine ⟨z, A, M, J, sol.rule, sol.step, ?_, ?_, ?_, sol.earlier, sol.native, sol.below,
    sol.account⟩
  · intro n G X a
    obtain ⟨B, r, χ, K, S, w, u, b, prep, hr, f, _⟩ := sol.shape _ _ _ a
    refine ⟨B, r, χ, K, S, w, u, b, prep, ?_⟩
    rcases lt_or_ge (projectumCof β) (theta β) with lt | ge
    · rw [Long.variable_height h l s lt]
      exact hr
    · rw [f ge]
      exact obj_cut h (start h)
  · intro n G B r χ K S w v m B' r' χ' K' S' w' prev a
    obtain ⟨_, _, _, _, _, _, eq, _, _, hr, f, _⟩ := sol.shape _ _ _ a
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := Batch.record_inj.mp eq
    exact sol.increasing _ _ _ _ _ _ _ _ v _ _ _ _ _ _ _ prev hr f
  · intro n G B r χ K S w j i W hn p v hj q
    obtain ⟨u, f⟩ := sol.answer _ _ _ _ _ _ _ _ _ _ _ hn p v hj q
    exact ⟨u, fun Y a => ⟨(f Y a).subset, (f Y a).acts, (f Y a).avoids⟩⟩

theorem regular_batch (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (hd : projectumCof β = projectum β) (e : Presentation E)
    (pg : Programs h Rq Rs (fun _ _ _ => False)) : ExistsBatch h l E Rq Rs := by
  obtain ⟨L, O, d, m⟩ := RegularBatch.uniform h l hd e id pg
  refine ⟨regularTests d, ?_⟩
  intro P g
  obtain ⟨z, A, M, J, sol⟩ := m P g
  refine ⟨z, A, M, J, sol.rule, sol.step, ?_, ?_, ?_, sol.earlier, sol.native, sol.below,
    sol.account⟩
  · intro n G X a
    obtain ⟨B, r, χ, K, S, w, u, b, prep, _, f, _⟩ := sol.shape _ _ _ a
    refine ⟨B, r, χ, K, S, w, u, b, prep, ?_⟩
    rw [f ((theta_le h (names h)).trans hd.ge)]
    exact obj_cut h (start h)
  · intro n G B r χ K S w v m B' r' χ' K' S' w' prev a
    obtain ⟨_, _, _, _, _, _, eq, _, _, hr, f, _⟩ := sol.shape _ _ _ a
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := Batch.record_inj.mp eq
    exact sol.increasing _ _ _ _ _ _ _ _ v _ _ _ _ _ _ _ prev hr f
  · intro n G B r χ K S w j i W hn p v hj q
    obtain ⟨u, f⟩ := sol.answer _ _ _ _ _ _ _ _ _ _ _ hn p v hj q
    exact ⟨u, fun Y a => ⟨(f Y a).subset, (f Y a).acts, (f Y a).avoids⟩⟩

theorem exists_batch (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (s : kappa β < theta β) {E : Obj β → Obj β → Prop} {Rq Rs : ObjRel5 β}
    (e : Presentation E) (pg : Programs h Rq Rs (fun _ _ _ => False)) :
    ExistsBatch h l E Rq Rs := by
  rcases (projectumCof_le h).eq_or_lt with hd | hd
  · exact regular_batch h l hd e pg
  · exact singular_batch h ⟨l, hd⟩ s e pg

end OrdinalRecursion.Splitting.LowLong
