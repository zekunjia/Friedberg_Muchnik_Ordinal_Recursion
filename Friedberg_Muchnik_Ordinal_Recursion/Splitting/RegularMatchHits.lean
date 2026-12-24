module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularMatchEngine

namespace OrdinalRecursion.Splitting.RegularMatch

@[expose] public section

open Ordinal Order High Addresses Single

universe u
variable {β κ : Ordinal.{u}}

open Matched NativeRun Tame Eval

variable {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β} {hk : κ ≤ projectum β}
  {E U : Obj β → Obj β → Prop}

namespace Engine

variable (D : Engine h l hk E U) {z t s H R V L A P q Q r y x M N W b i : Obj β}

def First (t q Q : Obj β) :=
  ∃ P, Fresh D.requests t P ∧ Mem (pair q Q) P

theorem first_native : Native3 Mem D.First := by
  have c := @Term.coord (Obj β) 3
  exact (((D.packets.fresh_native h).apply (c 0).lift .last).conj
    (.matrix ((simple_pair (c 1).lift.simple (c 2).lift.simple).mem Term.last.simple))).ex

theorem first_info (a : D.First t q Q) : Cut (sigmaOneCof β) t ∧ E q Q := by
  obtain ⟨P,f,m⟩ := a
  obtain ⟨A,e,g⟩ := ((D.packets.fresh_iff f).mp m).1
  obtain ⟨_,_,eq,v⟩ := (D.packets.cover _).mpr ⟨_,_,e,g⟩
  obtain ⟨rfl,rfl⟩ := pair_eq.mp eq
  exact ⟨D.packets.domain _ _ e,v⟩

theorem first (c : E q Q) : ∃! t, D.First t q Q := by
  obtain ⟨t,P,f,m⟩ := D.packets.first h (x:=pair q Q) ⟨_,_,rfl,c⟩
  exact ⟨_,⟨P,f,m⟩,fun _ ⟨_,u,g⟩ => D.packets.unique_time u f g m⟩

def Hit (z t q y : Obj β) := ∃ V, Value D.Next z t V ∧ RowAt (snd V) q y

theorem hit_native (z : Obj β) : Native2 Mem (fun q y => ∃ t, D.Hit z t q y) := by
  have c := @Term.coord (Obj β) 2
  have t := (Term.last (v := coords (α := Obj β) 2)).lift
  exact ((D.value_native.apply (.param z) t .last).conj
    (.matrix ((simple_pair (c 0).lift.lift.simple (c 1).lift.lift.simple).mem
      (simple_snd Term.last.simple)))).ex.ex

theorem edge (v : Value D.Next z t V) (m : D.Hit z t q y) :
    Mem y (fst V) ∧ ∃ Q, D.First t q Q ∧ Mem y (fst Q) ∧
      ¬ Mem y (field 1 Q) ∧ Wide (meet (fst Q) (fst V)) := by
  obtain ⟨W,w,p⟩ := m
  obtain rfl := v.unique D.single w
  obtain ⟨H,P,_,_,_,f,_,_,c⟩ := D.unpack v
  obtain ⟨_,_,u,d,md,e,b⟩ := (row_edges h l (H:=H) (P:=P) (L:=fst V) (q:=q) (y:=y)).mp
    (c.subset h l p)
  obtain ⟨r,Q,rfl,_⟩ := (D.packets.cover _).mpr ⟨t,((D.packets.fresh_iff f).mp md).1⟩
  rw [fst_pair] at e
  rw [snd_pair] at b
  subst r
  exact ⟨u,Q,⟨P,f,md⟩,b⟩

theorem hit_first (m : D.Hit z t q y) : ∃ Q, D.First t q Q := by
  obtain ⟨V,v,p⟩ := m
  obtain ⟨_,Q,u,_⟩ := D.edge v ⟨_,v,p⟩
  exact ⟨Q,u⟩

theorem hit_single (m : D.Hit z t q x) (u : D.Hit z s q y) : x = y := by
  obtain ⟨Q,a⟩ := D.hit_first m
  obtain ⟨P,b⟩ := D.hit_first u
  have c := (D.first_info a).2
  obtain rfl := D.names.list.single _ _ _ c (D.first_info b).2
  obtain rfl := (D.first c).unique a b
  obtain ⟨V,v,p⟩ := m
  obtain ⟨W,w,r⟩ := u
  obtain rfl := v.unique D.single w
  obtain ⟨_,_,_,_,_,_,_,_,k⟩ := D.unpack v
  exact (independent h l (edges_sub h l) k p r (.inl rfl)).2

theorem same_time (m : D.Hit z t q y) (u : D.Hit z t r y) : q = r := by
  obtain ⟨V,v,p⟩ := m
  obtain ⟨W,w,b⟩ := u
  obtain rfl := v.unique D.single w
  obtain ⟨_,_,_,_,_,_,_,_,k⟩ := D.unpack v
  exact (independent h l (edges_sub h l) k p b (.inr rfl)).1

theorem decreases (m : D.Hit z t q y) (u : D.Hit z s r y) (lt : Mem s t) : Mem q r := by
  obtain ⟨V,v,p⟩ := m
  obtain ⟨W,w,b⟩ := u
  obtain ⟨H,P,_,_,g,_,_,_,c⟩ := D.unpack v
  obtain ⟨⟨cq,_⟩,n,_⟩ := (row_edges h l (H:=H) (P:=P) (L:=fst V) (q:=q) (y:=y)).mp
    (c.subset h l p)
  obtain ⟨_,_,_,_,_,_,_,_,k⟩ := D.unpack w
  have cr := (limits (edges_sub h l) (k:=r) (x:=y) (k.subset h l b)).1
  rcases Tame.compare cq cr with e|e|e
  · exact e
  · exact (n ⟨_,D.in_history g lt w,r,cr,.inr e.symm,by rw [snd_pair]; exact b⟩).elim
  · exact (n ⟨_,D.in_history g lt w,r,cr,.inl e,by rw [snd_pair]; exact b⟩).elim

theorem interference (a : D.First t q Q) (v : Value D.Next z t V)
    (u : Wide (meet (fst Q) (fst V))) (no : ∀ x, ¬D.Hit z t q x)
    (m : Mem y (meet (fst Q) (fst V))) (cut : ¬Mem y (field 1 Q)) :
    ∃ r, (Mem r q ∨ r = q) ∧ ∃ s, D.Hit z s r y := by
  obtain ⟨H,P,_,_,g,f,_,_,c⟩ := D.unpack v
  obtain ⟨P',f',b⟩ := a
  obtain rfl := (D.packets.fresh_total h _ (D.time v)).unique f f'
  by_cases e : Blocked H q y
  · obtain ⟨w,m,r,_,l,p⟩ := e
    obtain ⟨s,_,W,w,rfl⟩ := ((g.exact D.single) _).mp m
    rw [snd_pair] at p
    exact ⟨r,l,s,_,w,p⟩
  have cq := D.names.list.domain _ _ (D.first_info ⟨P,f,b⟩).2
  obtain ⟨mq,ml⟩ := mem_meet.mp m
  have ed : RowAt (edges h l H P (fst V)) q y := by
    refine (row_edges h l).mpr ⟨⟨cq,within (D.domain v ml)⟩,e,ml,_,b,?_,?_⟩
    · exact fst_pair _ _
    · rw [snd_pair]; exact ⟨mq,cut,u⟩
  obtain ⟨r,a,t⟩ := unmatched h l (edges_sub h l) c ed (fun x p => no x ⟨_,v,p⟩)
  exact ⟨r,.inl a,_,_,v,t⟩

theorem assigned (hd : projectumCof β = projectum β) (a : D.First t q Q)
    (v : Value D.Next z t V) (cb : Cut (projectum β) (field 1 Q)) (u : Wide (meet (fst Q) (fst V))) :
    ∃ y, D.Hit z t q y := by
  have cq := D.names.list.domain _ _ (D.first_info a).2
  obtain ⟨i,ci,rfl⟩ := (cut_iff h (projectum_le h) _).mp cq
  have b := (projectum_limit h).succ_lt ci
  obtain ⟨j,cj,g⟩ := regular_partial_bound h hd b (D.hit_native z)
    (fun _ _ _ _ _ _ ⟨_,p⟩ ⟨_,q⟩ => D.hit_single p q)
  obtain ⟨k,ck,eq⟩ := (cut_iff h (projectum_le h) _).mp cb
  have m := max_lt cj ck
  obtain ⟨y,my,d⟩ := u _ ((cut_point h (m.trans_le (projectum_le h))).mpr m)
  by_contra! no
  obtain ⟨r,rq,s,w⟩ := D.interference a v u no my
    (fun e => d (toZFSet_subset_toZFSet_iff.mpr (le_max_right j k) (show Cut k y by rw [eq] at e; exact e)))
  have hr : Cut (succ i) r := by
    rcases rq with r|rfl
    · exact toZFSet_subset_toZFSet_iff.mpr (lt_succ i).le r
    · exact (cut_point h _).mpr (lt_succ i)
  have cy := within (D.domain v (mem_meet.mp my).2)
  exact d (toZFSet_subset_toZFSet_iff.mpr (le_max_left j k) (g _ _ hr cy ⟨s,w⟩))

end Engine

end

end OrdinalRecursion.Splitting.RegularMatch
