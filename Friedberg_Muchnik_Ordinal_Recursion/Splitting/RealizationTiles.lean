module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RealizationPayments

namespace OrdinalRecursion.Splitting.Friedman.Coding

@[expose] public section

open Ordinal Order Schedule

universe u

open High

namespace Machine

variable {F : Obj height.{u} → Prop} (d : Machine F) {m n : Stage.{u}}
  {x r s U W Y q j : Obj height.{u}}

theorem name (U : Obj height.{u}) : ∃ q n, d.E q U ∧ Mem q (bound (stamp n)) := by
  obtain ⟨q,p⟩ := d.names.list.onto U
  have c := d.names.list.domain _ _ p
  rw [projectum_eq] at c
  obtain ⟨n,b⟩ := below c
  exact ⟨q,n,p,b⟩

theorem tile_stable (a : Mem r (bound (stamp n))) (b : Mem r (bound (stamp m))) (s : Obj height) :
    tile (d.B n) r s = tile (d.B m) r s := by
  obtain ⟨k,e,t⟩ := entry_spec ((show Cut alpha _ from bound_row n).of_mem a)
  rw [tile,tile,e,d.columnAt_stamp ((t _).mp a),d.columnAt_stamp ((t _).mp b)]

theorem tile_large (a : Mem r (bound (stamp n))) (b : Mem s time) (m : Stage.{u}) :
    d.Large m (tile (d.B n) r s) := by
  have cr : Mem r rows := (show Cut alpha _ from bound_row n).of_mem a
  obtain ⟨k,e,t⟩ := entry_spec cr
  unfold tile
  rw [e, d.columnAt_stamp ((t _).mp a)]
  exact Long.large_column limit cof_below d.solution.env.live d.scale (row_cut cr)
    (row_cut (time_row b)) (row_cut (time_row (stamp_time k))) (d.step k).plan.1.1 _ _ _

theorem forbidden (a : Mem r (bound (stamp n))) (b : Mem s time)
    (p : F (Eval.pair r s)) : ¬positive d.A₀ (tile (d.B n) r s) := by
  intro h
  obtain ⟨k, rfl⟩ := of_time b
  obtain ⟨q,m,v,c⟩ := d.name (tile (d.B n) r (stamp k))
  let l := max (max n k) m
  have nl : n ≤ l := le_sup_left.trans le_sup_left
  have kl : k ≤ l := le_sup_right.trans le_sup_left
  have ml : m ≤ l := le_sup_right
  have r' := bound_mono nl _ a
  have enabled : d.Enabled l (tile (d.B n) r (stamp k)) :=
    .inr ⟨_,_,r',(obj_mem limit _ _).mpr (kl.trans_lt (next_gt _ _)),p,d.tile_stable a r' _⟩
  have large := d.large_mono (n := l) le_rfl (Y := meet (tile (d.B n) r (stamp k))
    (tile (d.B n) r (stamp k))) (fun _ t => mem_meet.mpr ⟨t,t⟩) (d.tile_large a b l)
  obtain ⟨x,u,t⟩ := d.paid enabled v (bound_mono ml _ c) large
  exact ((d.account x).mp (h _ u)).2.2 l t

theorem free (a : Mem r (bound (stamp n))) (p : ¬F (Eval.pair r s)) :
    positive d.A₀ (tile (d.B n) r s) := by
  intro x u
  obtain ⟨k,e,t⟩ := entry_spec ((show Cut alpha _ from bound_row n).of_mem a)
  have h := (Long.mem_column limit cof_below).mp u
  have c := Addresses.within limit cof_below le_rfl h.domain
  rw [projectum_eq] at c
  refine (d.account _).mpr ⟨c, fun f => Addresses.no_one limit cof_below le_rfl (f ▸ h.domain), ?_⟩
  intro m v
  rcases lt_or_ge m k with lt | ge
  · have earlier := (d.earlier k x).mpr (.inr ⟨m,lt,v⟩)
    rw [tile,e,d.columnAt_stamp ((t _).mp a)] at u
    exact Long.Fresh.avoids cof_below (d.step k).plan.1 u earlier
  obtain ⟨W, en, y, _⟩ := d.source v
  rcases en with rfl | ⟨r',s',_,_,yes,rfl⟩
  · obtain ⟨_,_,_,_,j,_,l,_,_,z⟩ := mem_tail.mp y
    have eq := (h.unique cof_below z).2.2.1
    rw [← eq, e] at l
    exact ge.not_gt ((obj_mem limit _ _).mp l)
  · obtain ⟨rfl,rfl,_⟩ := h.unique cof_below ((Long.mem_column limit cof_below).mp y)
    exact p yes

theorem tile_iff (a : Mem r (bound (stamp n))) (b : Mem s time) :
    positive d.A₀ (tile (d.B n) r s) ↔ ¬F (Eval.pair r s) :=
  ⟨fun p v => d.forbidden a b v p, d.free a⟩

end Machine

end
end OrdinalRecursion.Splitting.Friedman.Coding
