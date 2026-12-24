module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPrioritySchedule

@[expose] public section

namespace OrdinalRecursion.Splitting.LowPriority.Setup

open Ordinal Order High Decision Single Addresses Eval Schedule Approximation Splitting.Priority

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  (d : Setup h l) {a b c g u : StrictCofinalityIndex β}
  {k j i x y t F W U P q r Y p V ν : Obj β}

theorem reply (m : d.C a = quintuple q i W ν F) :
    Reply h d.D d.E d.L d.z i W ν F (d.atStage a).s (d.atStage a).Y := by
  apply d.solution.answer _ _ _ _ _ _ _ _ _ _ (obj_cut h a) (d.atStage a).pass
  rw [←m]
  exact (d.atStage a).installed

theorem omitted (m : d.C a = quintuple q i W ν F) (v : Mem x (d.atStage a).Y) :
    ¬ d.A i x := by
  by_cases e : Cut (projectum β) x
  · apply (d.solution.account i x e).mpr
    right
    refine ⟨obj h a,q,W,ν,F,(d.atStage a).s,_,(d.atStage a).w,?_,v⟩
    rw [←m]; exact (d.atStage a).record
  exact fun p => e (d.solution.below _ _ p)

theorem missing (e : Cut (projectum β) x) (r : ¬ d.A i x) :
    x = oneObj h ∨ ∃ a q W ν F, d.C a = quintuple q i W ν F ∧ Mem x (d.atStage a).Y := by
  rcases (d.solution.account _ _ e).mp r with u|⟨n,data,W,ν,F,s,Y,w,p,v⟩
  · exact .inl u
  obtain ⟨a,rfl⟩ := of_cut h (d.cut_record p)
  have t := d.single (d.atStage a).record p
  obtain ⟨c,y⟩ := Eval.pair_eq.mp (Eval.pair_eq.mp t).1
  have m := (Eval.pair_eq.mp y).2
  exact .inr ⟨a,data,W,ν,F,c,m.symm ▸ v⟩

theorem compatible (a : StrictCofinalityIndex β) (c : positive (d.A i) U) :
    Compatible d.E (d.G a) i U := by
  rintro ⟨n,X,z,m,e,t,p⟩
  obtain ⟨_,w⟩ := (d.prior_of_pass (d.atStage a).pass).mp m
  obtain ⟨b,rfl⟩ := of_cut h (d.cut_record w)
  obtain rfl := d.single w (d.atStage b).record
  simp only [response,pairTriple,triple,fst_pair,snd_pair] at e t
  rcases d.output (d.at_step b) with r|⟨u,i',W,j,_,_,_,_,F,_,r⟩
  · rw [(d.atStage b).blank _ r] at t
    exact mem_not_zero h _ t
  · change fst (snd (d.C b)) = i at e
    rw [r,quintuple,snd_pair,fst_pair] at e
    subst i
    exact d.omitted r t (c _ p)

theorem mask (c : positive (d.A i) U) :
    ∀ y, Mem y U → Mem y (source h l) ∧ y ≠ oneObj h := by
  intro y m
  have b := d.solution.below i y (c _ m)
  exact ⟨b,fun e => (d.solution.account i y b).mpr (.inl e) (c _ m)⟩

theorem hit (m : d.C a = quintuple q i W ν F) (u : Fills d.D d.L d.z i W) :
    ∃ x, Mem x W ∧ ¬ d.A i x := by
  have r := d.reply m
  obtain ⟨X,b,_⟩ := d.solution.live.total _ _ _ r.exposure
  have y := r.nonempty X b (Classical.byContradiction fun t => u ⟨_,_,b,t⟩)
  by_contra! no
  exact y (eq_zero_of_none h fun x v => d.omitted m v (no x (r.subset v)))

theorem force (m : Request h d.a (obj h a) (d.H a) i j (meet (tail h l (obj h a)) U)
    q (d.C a)) (v : Fills d.D d.L d.z i (meet (tail h l (obj h a)) U))
    (p : positive (d.A i) U) : False := by
  obtain ⟨_,_,e⟩ := m
  obtain ⟨x,t,k⟩ := d.hit e v
  exact k (p x (mem_meet.mp t).2)

theorem on_fire (f : d.Fires g a) :
    ∃ i q, Bit h i ∧ Cancel h l d.a (obj h a) (d.H a) (obj h g) i q (d.C a) := by
  obtain ⟨z,_,v⟩ := d.at_step a
  have ne : fst (d.C a) ≠ (ops h).empty := by rw [←d.data_eq]; exact f.1
  obtain ⟨_,y,_,u⟩ := v.resolve_left fun r => ne (r.2 ▸ fst_pair _ _)
  rw [←f.2]
  rcases u with ⟨_,t⟩|⟨_,m⟩
  · rw [key,loc,d.data_eq,t.top,reset,fst_pair,fst_pair,fst_pair]
    exact ⟨_,_,.inl rfl,t⟩
  · obtain ⟨_,_,p⟩ := m.resolve_right fun r => ne (r.2 ▸ fst_pair _ _)
    obtain ⟨i,_,_,_,b,_,_,_,_,t⟩ := p.resolve_right fun k => ne k.2.top
    rw [key,loc,d.data_eq,t.top,event,fst_pair]
    exact ⟨i,_,b,t⟩

theorem requested (m : d.C a = quintuple q i W ν F) :
    ν = obj h a ∧ ∃ j, Entries h d.a i j (obj h a) (d.H a) F ∧
      ((j = obj h a ∧ ∀ x, Mem x W → Mem x (tail h l j)) ∨
       ∃ k r, d.Fires k a ∧ Threshold h (d.H a) (obj h k) j ∧
         Mark (d.H a) r ∧ W = block h l (obj h k) j r) := by
  by_cases t : Active h (d.row a)
  · obtain ⟨k,y⟩ := d.priority t
    obtain ⟨_,_,_,j,r,s,h',_,g,v⟩ := d.on_fire y
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := quintuple_eq.mp (m.symm.trans v)
    exact ⟨rfl,j,g,.inr ⟨k,r,y,s,h',rfl⟩⟩
  have empty : fst (d.C a) = (ops h).empty := by
    rw [←d.data_eq]; exact not_not.mp t
  obtain ⟨z,_,v⟩ := d.at_step a
  obtain ⟨_,_,_,u⟩ := v.resolve_left fun r =>
    blank_ne_request h _ _ _ _ _ _ (r.2.symm.trans m)
  obtain ⟨_,q⟩ := u.resolve_left fun r => pair_not_empty h _ _ (r.2.top.symm.trans empty)
  obtain ⟨_,_,p⟩ := q.resolve_right fun r =>
    blank_ne_request h _ _ _ _ _ _ (r.2.symm.trans m)
  obtain ⟨_,_,e,b⟩ := p.resolve_left fun ⟨_,_,_,_,_,_,_,_,_,r⟩ =>
    pair_not_empty h _ _ (r.top.symm.trans empty)
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := quintuple_eq.mp (m.symm.trans b)
  exact ⟨rfl,_,e,.inl ⟨rfl, fun _ u => (mem_meet.mp u).1⟩⟩

end OrdinalRecursion.Splitting.LowPriority.Setup
