module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ExclusionEvaluation
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TameStages

namespace OrdinalRecursion.Splitting.Friedman.Visit

@[expose] public section

open Ordinal Order High Coding

universe u

open Decision

namespace Data

variable {Γ : Type (u + 1)} {σ : Scope Γ (Obj height.{u})} {Z : Γ → Data.{u}}
  {A G X R V T U : Γ → Obj height} {d : Data.{u}} {a r t x y z H : Obj height.{u}}

variable {v b τ : Obj height.{u}}

theorem trans {δ : Ordinal.{u}} (c : Cut δ a) (m : Mem b a) (k : Mem x b) : Mem x a := by
  obtain ⟨i,_,e⟩ := mem_toZFSet_iff.mp c
  rw [Mem, ← e] at m ⊢
  exact (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans k m

theorem active_cut : d.Active (cut a H) b ↔ Mem b a ∧ d.Active H b := by
  constructor
  · rintro ⟨x,u,p⟩
    obtain ⟨m,h⟩ := cut_row.mp p
    exact ⟨m,x,u,h⟩
  · rintro ⟨m,x,u,p⟩
    exact ⟨x,u,cut_row.mpr ⟨m,p⟩⟩

theorem action_cut (c : Cut alpha a) (m : Mem b a) :
    d.Action b (cut a H) r t ↔ d.Action b H r t := by
  have e : cut b (cut a H) = cut b H := cut_eq fun x u _ =>
    cut_row.trans (and_iff_right (trans c m u))
  simp only [Action,e,cut_row,active_cut,m,true_and]

theorem action_eligible (g : Good d) (l : Mem b d.N) (h : Mem v d.N)
    (e : d.Action b d.orders v t) : d.EligibleNow (cut b d.orders) v := by
  rcases e.2 with ⟨u,c,_,p⟩ | ⟨_,m⟩
  · exact (g.choice l p h c).2.2.1
  · exact (mem_delta.mp m).2.2.1

noncomputable def before (d : Data.{u}) (a : Obj height) := d.bans a (cut a d.orders)
noncomputable def atVisit (d : Data.{u}) (a : Obj height) := d.delta a (cut a d.orders)

theorem before_row (c : Cut alpha a) :
    RowAt (d.before a) r t ↔ Mem r d.N ∧ Mem t time ∧
      (RowAt d.past r t ∨ (¬Mem t d.n ∧
        (d.Tested r ∨ ∃ b, Mem b a ∧ d.Action b d.orders r t))) := by
  rw [before,row_bans,Banned]
  have e (b : Obj height) : Mem b a ∧ d.Action b (cut a d.orders) r t ↔
      Mem b a ∧ d.Action b d.orders r t := and_congr_right (action_cut c)
  simp only [e]

theorem Good.prefix (g : Good d) (m : Mem a d.N) : Included (d.before a) d.result := by
  intro x t
  obtain ⟨r,s,rfl,_,_⟩ := productObj_iff.mp (mem_bans.mp t).1
  obtain ⟨u,v,p⟩ := (before_row (g.bound.of_mem m)).mp t
  refine row_bans.mpr ⟨u,v,?_⟩
  rcases p with e|⟨e,h|⟨b,y,z⟩⟩
  · exact .inl e
  · exact .inr ⟨e,.inl h⟩
  · exact .inr ⟨e,.inr ⟨b,trans g.bound m y,z⟩⟩

theorem delta_after (g : Good d) (m : Mem a d.N) (h : d.Active d.orders a)
    (k : Mem a b) (c : Mem b d.N) (p : d.EligibleNow (cut b d.orders) v)
    (mv : Mem v d.N) (l : ¬Mem v a) :
    Mem v (d.atVisit a) := by
  have f := ((g.solves.row (g.in_span m)).mp h.choose_spec.2).2.2.1.1.1
  have a' := g.bound.of_mem m
  have lt : Mem a v := by
    rcases Tame.compare a' (g.bound.of_mem mv) with q | e | q
    · exact q
    · exact (zero_ne_one limit (f.symm.trans (e.symm ▸ p.1.1))).elim
    · exact (l q).elim
  refine mem_delta.mpr ⟨mv,lt,⟨p.1,?_⟩,p.2 _ lt (active_cut.mpr ⟨k,h⟩)⟩
  intro i hi m
  obtain ⟨u,w⟩ := active_cut.mp m
  exact p.2 i hi (active_cut.mpr ⟨trans (g.bound.of_mem c) k u,w⟩)

theorem ban_skipped (m : Mem a d.N) (p : d.Ready a) (q : ¬d.Active d.orders a)
    (b : Mem v (d.atVisit a)) (h : Mem t time) (y : ¬Mem t d.n) :
    RowAt d.result v t :=
  row_bans.mpr ⟨(mem_delta.mp b).1,h,.inr ⟨y,.inr ⟨a,m,p,.inr ⟨q,b⟩⟩⟩⟩

end Data

end
end OrdinalRecursion.Splitting.Friedman.Visit
