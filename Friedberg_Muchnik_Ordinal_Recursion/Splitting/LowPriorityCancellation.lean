module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityTrigger

@[expose] public section

namespace OrdinalRecursion.Splitting.LowPriority.Setup

open Ordinal Order High Decision Single Addresses Eval Schedule Approximation Splitting.Priority

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {low : sigmaOneCof β < projectum β}
  (d : Setup h low) {a b c l u : StrictCofinalityIndex β}
  {k j y t U P i Y p V w r : Obj β}

def Killed (l a : StrictCofinalityIndex β) :=
  ∃ t, a ≤ t ∧ ∃ j ≤ l, d.Fires j t

theorem untouched (m : Mark (d.H a) r) (s : ¬ d.Killed l a) (i : Obj β) :
    positive (d.A i) (cone h low (obj h l) (obj h a) r) := by
  intro x e
  obtain ⟨k,_,j,cj,y,_,z,q,f,u⟩ := (mem_cone h low).mp e
  by_contra no
  obtain ⟨t,b,W,ν,F,v,g⟩ := (d.missing (RegularMatch.within z.domain) no).resolve_left z.ne_one
  have c := (d.reply v).subset g
  rcases lt_or_ge t a with early|late
  · have e := m.2.1 _ (d.present early)
    rw [d.index_eq] at e
    exact u (row_unique ((d.atStage t).onRow.2.2 x g) z.row ▸ e)
  obtain ⟨_,n,_,j'⟩ := d.requested v
  rcases j' with ⟨rfl,w⟩|⟨u,b,f',_,_,rfl⟩
  · obtain ⟨_,_,_,_,_,_,p,v'⟩ := (mem_tail h low).mp (w x c)
    rw [← (z.unique p).2.1] at v'
    rcases late.eq_or_lt with rfl|lt
    · exact f v'
    exact f (((ZFSet.isOrdinal_toZFSet _).mem cj).isTransitive.mem_trans ((obj_mem h _ _).mpr lt) v')
  · obtain ⟨rfl,_,_⟩ := z.unique ((mem_block h low).mp c)
    exact s ⟨t,late,u,le_of_not_gt fun w => q ((obj_mem h _ _).mpr w),f'⟩

theorem cancelled (m : Mark (d.H a) r) (s : d.Killed l a) :
    ∃ i, ¬ positive (d.sides i) (cone h low (obj h l) (obj h a) r) := by
  obtain ⟨t,⟨at',k,kl,f⟩,first⟩ :=
    wellFounded_lt.has_min {t | a ≤ t ∧ ∃ j ≤ l, d.Fires j t} s
  obtain ⟨i,q,bit,j,y,v,w,F,_,c⟩ := d.on_fire f
  have before : ¬Mem (obj h a) j := by
    apply least_le v
    rintro ⟨z,u,n,b,m⟩
    obtain ⟨r,x,rfl⟩ := d.read u
    obtain ⟨e,g⟩ := d.priority n
    rw [d.time,obj_mem] at b
    rw [g.2,obj_mem] at m
    exact first r ⟨le_of_not_gt b,e,(le_of_not_gt m).trans kl,g⟩ x
  have after : ¬Mem y r := by
    apply least_le m
    intro z u
    obtain ⟨p,v,rfl⟩ := d.read u
    exact w.2.1 _ (d.present (v.trans_le at'))
  have full : Fills d.D d.L d.z i (block h low (obj h k) j y) := by
    rintro ⟨s,X,p,small⟩
    exact small (block_large h low d.D d.solution.live p (obj_cut h _) v.1 w.1)
  obtain ⟨x,u,n⟩ := d.hit c full
  have v : Mem x (cone h low (obj h l) (obj h a) r) :=
    (mem_cone h low).mpr ⟨_, obj_cut h k,j,v.1,y,w.1,(mem_block h low).mp u,
      fun g => kl.not_gt ((obj_mem h _ _).mp g),before,after⟩
  rcases bit with rfl|rfl
  · exact ⟨false,fun p => n (p x v)⟩
  exact ⟨true,fun p => n (p x v)⟩

end OrdinalRecursion.Splitting.LowPriority.Setup
