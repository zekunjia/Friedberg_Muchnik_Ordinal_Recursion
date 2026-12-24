module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RealizationPreparation
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Hit

namespace OrdinalRecursion.Splitting.Friedman.Coding

@[expose] public section

open Ordinal Order Schedule

universe u

open High

variable {m n : Stage.{u}} {B k w G V r s x : Obj height.{u}}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj height.{u})} {A K R S : Γ → Obj height}

noncomputable def date (B : Obj height.{u}) := fst (snd B)
noncomputable def current (B : Obj height.{u}) := fst (snd (snd B))
noncomputable def past (B : Obj height.{u}) := fst (snd (snd (snd B)))
noncomputable def table (B : Obj height.{u}) := snd (snd (snd (snd B)))

theorem date_pack : date (pack k w G V) = k := by simp only [date, pack, fst_pair, snd_pair]
theorem current_pack : current (pack k w G V) = w := by
  simp only [current, pack, Eval.triple, fst_pair, snd_pair]
theorem past_pack : past (pack k w G V) = G := by
  simp only [past, pack, Eval.triple, fst_pair, snd_pair]
theorem table_pack : table (pack k w G V) = V := by
  simp only [table, pack, Eval.triple, snd_pair]

theorem simple_date (a : Simple v A) : Simple v (fun z => date (A z)) := simple_fst (simple_snd a)

noncomputable def columnAt (B k : Obj height.{u}) :=
  Long.branch (k = date B) (current B) (lookup limit rows (fun a => RowAt (past B) k a))

theorem simple_columnAt (a : Simple v A) (k : Simple v K) :
    Simple v (fun z => columnAt (A z) (K z)) :=
  Long.simple_branch (k.eq (simple_date a)) (simple_fst (simple_snd (simple_snd a)))
    (Simple.lookup limit (p := fun z x => RowAt (past (A z)) (K z) x) (Term.param rows).simple
      (Short.simple_row (simple_fst (simple_snd (simple_snd (simple_snd a)))).lift
        k.lift Term.last.simple))

noncomputable def tile (B r s : Obj height.{u}) :=
  Long.column limit cof_below r s (entry r) (columnAt B (entry r))

theorem simple_tile (a : Simple v A) (r : Simple v R) (s : Simple v S) :
    Simple v (fun z => tile (A z) (R z) (S z)) :=
  Long.simple_column limit cof_below r s (simple_entry r) (simple_columnAt a (simple_entry r))

theorem tile_domain (e : Mem x (tile B r s)) : Addresses.Domain limit (projectum height) x :=
  ((Long.mem_column limit cof_below).mp e).domain

def Later (k x : Obj height.{u}) := ∃ r, Mem r rows ∧ Long.Tail limit r k x

theorem bounded_later (k : Simple v K) (a : Simple v A) :
    Bounded Mem v (fun z => Later (K z) (A z)) :=
  (Term.param rows).simple.bex (Long.bounded_tail limit cof_below Term.last.simple k.lift a.lift)

noncomputable def tail (k : Obj height.{u}) := Long.select limit rows (Later k)

theorem simple_tail (k : Simple v K) : Simple v (fun z => tail (K z)) :=
  Long.simple_select limit (P := fun z => Later (K z)) (Term.param rows).simple
    (bounded_later k.lift Term.last.simple)

theorem mem_tail : Mem x (tail k) ↔ Later k x := by
  rw [tail, Long.mem_select limit rows (bounded_later (Term.param k).simple (Term.coord 0).simple)]
  refine and_iff_right_of_imp ?_
  rintro ⟨_,_,e⟩
  change Cut alpha x
  rw [← projectum_eq]
  exact Addresses.within limit cof_below le_rfl e.domain

theorem tail_domain (e : Mem x (tail k)) : Addresses.Domain limit (projectum height) x := by
  obtain ⟨_,_,a⟩ := mem_tail.mp e
  exact a.domain

theorem tail_antitone (d : n ≤ m) : Included (tail (stamp m)) (tail (stamp n)) := by
  intro x u
  obtain ⟨r,cr,b,cb,i,ci,t,a⟩ := mem_tail.mp u
  obtain ⟨j,rfl⟩ := of_cut limit ci
  exact mem_tail.mpr ⟨r,cr,b,cb,_,ci,(obj_mem limit _ _).mpr (d.trans_lt
    ((obj_mem limit _ _).mp t)),a⟩

theorem tile_tail (a : Mem r rows) (b : Mem s time) (d : Mem (stamp n) (entry r))
    (cw : Cut (projectum height) (columnAt B (entry r))) :
    Included (tile B r s) (tail (stamp n)) := by
  obtain ⟨i,e,_⟩ := entry_spec a
  intro x u
  refine mem_tail.mpr ⟨r,a,s,?_,entry r,?_,d,_,cw,(Long.mem_column limit cof_below).mp u⟩
  · rw [kappa_eq]; exact b
  · rw [e]; exact obj_cut _ _

end
end OrdinalRecursion.Splitting.Friedman.Coding
