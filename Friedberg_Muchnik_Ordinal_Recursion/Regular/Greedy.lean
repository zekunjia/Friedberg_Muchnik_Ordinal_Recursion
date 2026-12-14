module

public import Friedberg_Muchnik_Ordinal_Recursion.Decision.Greedy
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Carrier

@[expose] public section

namespace OrdinalRecursion.Regular

open Ordinal Order ZFSet Pairing Decision Greedy

universe u
variable {β α : Ordinal.{u}} {A : Obj β → Obj β → Obj β → Prop}
  {D F : Obj β} {conf : Obj β → Obj β → Prop}

theorem bit_history (h : IsSuccLimit β) (hc : sigmaOneCof β < projectum β)
    (pp : projectum β < β) (lt : α < projectum β)
    (v : Solves A (point h (lt.trans pp)) (two h) F) : F.val ∈ S (projectum β) := by
  have o := (omega0_le_of_isSuccLimit (sigmaOneCof_limit h)).trans_lt hc
  have cl : ClosedPairs (projectum β) := fun _ _ => code_lt_projectum h
  obtain ⟨η, lt', l, d⟩ := cl.above o (max_lt lt o)
  apply reflect_subset_of_le_projectum h (uniformization h) (projectum_mCardinal h pp)
    le_rfl l lt' F.property
  intro z hz
  obtain ⟨x, hx, y, hy, e⟩ := mem_prod.mp (v.1.subset hz)
  obtain ⟨i, hi, rfl⟩ := mem_toZFSet_iff.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_toZFSet_iff.mp hy
  rw [e]
  have t : succ (succ (0 : Ordinal.{u})) < ω :=
    isSuccLimit_omega0.succ_lt (isSuccLimit_omega0.succ_lt omega0_pos)
  exact pair_mem_S ((toZFSet_mem_S l).mpr (hi.trans ((le_max_left _ _).trans_lt d)))
    ((toZFSet_mem_S l).mpr (hj.trans (t.trans ((le_max_right _ _).trans_lt d))))

theorem bit_solve (h : IsSuccLimit β) (hc : sigmaOneCof β < projectum β)
    (pp : projectum β < β) (a : LocalRule A) (ha : α ≤ projectum β) :
    ∃ H, Solves A (point h (ha.trans_lt pp)) (two h) H := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    refine ⟨(ops h).empty, fun z hz => ((ops h).empty_spec z hz).elim, ?_⟩
    intro x hx
    obtain ⟨i, hi, _⟩ := mem_toZFSet_iff.mp (show Cut 0 x from hx)
    exact (hi.not_ge zero_le).elim
  | add_one α ih =>
    obtain ⟨H, v⟩ := ih ((lt_succ α).le.trans ha)
    exact a.extend h (ha.trans_lt pp) v
  | limit α hl ih =>
    have hb := ha.trans_lt pp
    let D := point h hb
    let L := pool h pp
    let p := fun z : Obj β => ∃ x, Mem x D ∧
      ∃ F, Mem F L ∧ Solves A x (two h) F ∧ Mem z F
    have b : Bounded Mem (coords 1) (fun w => p (w 0)) := by
      have z := @Term.coord (Obj β) 1 0
      have x := Term.last (v := coords (α := Obj β) 1)
      exact (Term.param D).simple.bex ((Term.param L).simple.bex
        ((a.bounded_solves x.lift (.param (two h)) .last).conj (.mem z.lift.lift .last)))
    obtain ⟨H, he⟩ := Bounded.separate (p := p) b L
    have agrees {i} {F : Obj β} (hi : i < α)
        (v : Solves A (point h (hi.trans hb)) (two h) F)
        (x : Obj β) (hx : Mem x (point h (hi.trans hb))) (y : Obj β) :
        RowAt H x y ↔ RowAt F x y := by
      unfold RowAt
      rw [he]
      constructor
      · rintro ⟨_, j, hj, G, _, w, eg⟩
        obtain ⟨t, ht, rfl⟩ := (cut_iff h hb.le j).mp hj
        have hx' := (w.1.row eg).1
        obtain ⟨k, hk, rfl⟩ := (cut_iff h (hi.trans hb).le x).mp hx
        exact (w.agree h _ _ v ((point_mem h _ _).mp hx') hk y).mp eg
      · intro e
        have mem := bit_history h hc pp (hi.trans_le ha) v
        exact ⟨(S_transitive _).mem_trans e mem, _, (point_mem h _ _).mpr hi, F, mem, v, e⟩
    refine ⟨H, ?_, ?_⟩
    · intro z hz
      obtain ⟨_, i, hi, F, _, v, et⟩ := (he _).mp hz
      obtain ⟨x, hx, y, hy, e⟩ := v.1 z et
      exact ⟨x, (isOrdinal_toZFSet α).isTransitive.mem_trans hx hi, y, hy, e⟩
    · intro x hx y hy
      obtain ⟨i, hi, rfl⟩ := (cut_iff h hb.le x).mp hx
      have hs := hl.succ_lt hi
      obtain ⟨F, v⟩ := ih _ hs (hs.le.trans ha)
      have eq : cut (point h (hi.trans hb)) H = cut (point h (hi.trans hb)) F := by
        apply cut_eq
        intro z hz
        exact agrees hs v z (toZFSet_subset_toZFSet_iff.mpr (lt_succ i).le hz)
      rw [eq, agrees hs v _ ((point_mem h _ _).mpr (lt_succ i))]
      exact v.2 _ ((point_mem h _ _).mpr (lt_succ i)) y hy

theorem selection (h : IsSuccLimit β) (hc : sigmaOneCof β < projectum β)
    (pp : projectum β < β) (b : LocalConflict conf) (U R : Obj β) :
    ∃ H M, Run h conf U (point h pp) R H M := by
  let D := point h pp
  have q := @Term.coord (Obj β) 2
  have st := bit_local (P := Enabled h conf U R) h
    (b.enabled h (.param U) (.param R) (q 0) (q 1).simple)
  obtain ⟨H, v⟩ := bit_solve h hc pp st le_rfl
  obtain ⟨M, he⟩ := Bounded.separate (p := IsSelected h U D R H)
    (bounded_marked h (.param U) (.param D) (.param R) (.param H) (.coord 0)) U
  exact ⟨H, M, v, fun e t => ((he e).mp t).2, fun e ha hm => (he e).mpr ⟨ha, hm⟩⟩

end OrdinalRecursion.Regular

end
