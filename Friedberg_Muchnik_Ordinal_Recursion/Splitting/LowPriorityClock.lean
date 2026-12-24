module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityCells
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PartialBound
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityView
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PriorityEvents

@[expose] public section

namespace OrdinalRecursion.Splitting.LowPriority

open Ordinal Order High Decision Single Addresses Eval Schedule Approximation Splitting.Priority

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  {x y a b k j r s t m n X Y H : Obj β}

noncomputable def payload (X : Obj β) := fst (fst (fst X))
noncomputable def response (X : Obj β) := snd (snd (fst X))
noncomputable def index (z : Obj β) := snd (snd z)

def OnRow (Y r : Obj β) := Cut (kappa β) r ∧
  (Y = zeroObj h → r = zeroObj h) ∧ ∀ x, Mem x Y → Row h (kappa β) x r

def Project (X m : Obj β) := ∃ r, Cut (kappa β) r ∧ OnRow h (response X) r ∧
    m = pair (payload X) r

theorem project_iff : Project h (pairTriple a s Y t) m ↔
    ∃ r, OnRow h Y r ∧ m = pair (fst a) r := by
  simp only [Project,pairTriple,payload,response,triple,fst_pair,snd_pair]
  exact exists_congr fun _ => and_iff_right_of_imp (fun z => z.1.1)

include l in
theorem projection : Projection (Project h) := by
  constructor
  · have u := (simple_fst (@Term.coord (Obj β) 2 0).lift.simple)
    have r := Term.last (v := coords (α := Obj β) 2)
    have d := simple_snd (simple_snd u)
    have t := (d.eq (Term.param (zeroObj h)).simple).implies
      (Bounded.eq r (.param (zeroObj h)))
    have b := d.ball (RegularMatch.bounded_row h l (kappa_spec h).1 .last r.lift)
    exact (Term.param (times h l)).simple.bex (((Bounded.cut h (cap h) r).conj
      (t.conj b)).conj ((Term.coord 1).lift.simple.eq
        (simple_pair (simple_fst (simple_fst u)) r.simple)))
  · rintro X _ _ ⟨r,_,⟨_,p,a⟩,rfl⟩ ⟨s,_,⟨_,q,b⟩,rfl⟩
    suffices r = s by rw [this]
    by_cases e : response X = zeroObj h
    · rw [p e,q e]
    by_contra ne
    exact e (eq_zero_of_none h fun x m => ne (row_unique (a x m) (b x m)))

def Least (P : Obj β → Prop) (v : Obj β) :=
  Cut (kappa β) v ∧ P v ∧ ∀ u, Mem u v → ¬P u

def Priorities (H k v : Obj β) :=
  ∀ z, Mem z H → Active h z → Mem (key z) k → Mem (fst z) v

def Epoch (H k v : Obj β) := Least (Priorities h H k) v

def Threshold (H k v : Obj β) := Least (fun w => ¬ Earlier h H w k) v

def Higher (H r : Obj β) := ∀ z, Mem z H → Mem (index z) r

def Mark (H r : Obj β) := Least (Higher H) r

theorem least_exists {P : Obj β → Prop} (a : ∃ t, P (obj h t)) :
    ∃ x, Least P x := by
  obtain ⟨t, b, r⟩ := wellFounded_lt.has_min {t | P (obj h t)} a
  refine ⟨_, obj_cut h t, b, ?_⟩
  intro y hy p
  obtain ⟨u, rfl⟩ := of_cut h ((obj_cut h t).of_mem hy)
  exact r u p ((obj_mem h _ _).mp hy)

theorem least_unique {P : Obj β → Prop} (a : Least P x) (b : Least P y) : x = y := by
  rcases Tame.compare a.1 b.1 with r | eq | r
  · exact (b.2.2 _ r a.2.1).elim
  · exact eq
  · exact (a.2.2 _ r b.2.1).elim

theorem least_le {P : Obj β → Prop} (a : Least P x) (u : P y) : ¬Mem y x :=
  fun r => a.2.2 _ r u

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y a : Γ → Obj β}

theorem priorities_test (G : Simple v x) (k : Simple v y) (r : Simple v a) :
    Bounded Mem v (fun w => Priorities h (x w) (y w) (a w)) :=
  G.ball ((bounded_active h Term.last.simple).implies
    (((simple_key Term.last.simple).mem k.lift).implies ((simple_fst Term.last.simple).mem r.lift)))

theorem higher_test (G : Simple v x) (r : Simple v y) :
    Bounded Mem v (fun w => Higher (x w) (y w)) :=
  G.ball ((simple_snd (simple_snd Term.last.simple)).mem r.lift)

include h in
theorem kappa_test (n : Simple v x) :
    Bounded Mem v (fun w => Cut (kappa β) (x w)) :=
  simple_matrix (p := fun i _ _ : Obj β => Cut (kappa β) i)
    (Bounded.cut h (cap h) (.coord 0)) n n n

theorem epoch_test (G : Simple v x) (k : Simple v y) (r : Simple v a) :
    Bounded Mem v (fun w => Epoch h (x w) (y w) (a w)) :=
  (kappa_test h r).conj ((priorities_test h G k r).conj
    (r.ball (priorities_test h G.lift k.lift Term.last.simple).neg))

theorem threshold_test (G : Simple v x) (k : Simple v y) (r : Simple v a) :
    Bounded Mem v (fun w => Threshold h (x w) (y w) (a w)) :=
  (kappa_test h r).conj ((bounded_earlier h G r k).neg.conj
    (r.ball (bounded_earlier h G.lift Term.last.simple k.lift).neg.neg))

include h in
theorem mark_test (G : Simple v x) (r : Simple v y) :
    Bounded Mem v (fun w => Mark (x w) (y w)) :=
  (kappa_test h r).conj ((higher_test G r).conj (r.ball (higher_test G.lift Term.last.simple).neg))
end

structure Past (n H : Obj β) : Prop where
  time : Cut (kappa β) n
  domain : ∀ z, Mem z H → Mem (fst z) n
  rows : ∀ i, Mem i n → ∃! m, RowAt H i m
  proper : ∀ z, Mem z H → z = pair (fst z) (snd z)
  small : ∀ z, Mem z H → Cut (kappa β) (index z)

include h in
theorem Past.threshold (p : Past n H) (k : Obj β) : ∃ b, Threshold h H k b := by
  obtain ⟨a,rfl⟩ := of_cut h p.time
  exact least_exists h ⟨a,fun ⟨z,m,_,b,_⟩ => b (p.domain z m)⟩

include h in
theorem Past.epoch (p : Past n H) (k : Obj β) : ∃ b, Epoch h H k b := by
  obtain ⟨a,rfl⟩ := of_cut h p.time
  exact least_exists h ⟨a,fun z m _ _ => p.domain z m⟩

include h in
theorem Past.mark (p : Past n H) : ∃ b, Mark H b := by
  obtain ⟨a,rfl⟩ := of_cut h p.time
  let F i r := ∃ z, Mem z H ∧ fst z = i ∧ index z = r
  have nf : StrictGraph Mem F := by
    have u := Term.last (v := coords (α := Obj β) 2)
    have t := @Term.coord (Obj β) 2
    exact (SigmaOne.matrix ((Term.param H).simple.bex
      (((simple_fst u.simple).eq (t 0).lift.simple).conj
        ((simple_snd (simple_snd u.simple)).eq (t 1).lift.simple)))).strict
  have tot : TotalOn a.val F := by
    intro i m
    obtain ⟨w,e,v⟩ := p.rows i m
    refine ⟨_, ⟨pair i w,e,fst_pair _ _,rfl⟩,?_⟩
    rintro _ ⟨z,c,rfl,rfl⟩
    have eq := v (snd z) (show Mem (pair (fst z) (snd z)) H from p.proper z c ▸ c)
    rw [←eq, ←p.proper z c]
  obtain ⟨b,q,s⟩ := total_bound h a.property nf tot
    (by rintro _ _ _ ⟨z,c,_,rfl⟩; exact p.small z c)
  exact least_exists h ⟨⟨b,q⟩,fun z m => s _ _ (p.domain z m) ⟨z,m,rfl,rfl⟩⟩

theorem earlier_exists {E : Obj β → Obj β → Prop} {G : Obj β}
    (e : Presentation E) (cn : Cut (kappa β) n)
    (v : View h l E (Project h) n G H) : Past n H := by
  have eq (z) (m : Mem z H) : z = pair (fst z) (snd z) ∧ Mem (fst z) n := by
    obtain ⟨i,p,q,_,rfl⟩ := v.2.1.1 _ m
    simp only [fst_pair,snd_pair,p,and_self]
  refine ⟨cn,fun z m => (eq z m).2,?_,fun z m => (eq z m).1,?_⟩
  · intro i m
    obtain ⟨x,p⟩ := v.prior h l e m
    obtain ⟨a,_,c⟩ := v.2.1.2 i m
    exact ⟨a,c,fun b d => (projection h l).single _ _ _ (v.value h l p d) (v.value h l p c)⟩
  · intro z m
    obtain ⟨i,p,q,_,rfl⟩ := v.2.1.1 _ m
    obtain ⟨x,u⟩ := v.prior h l e p
    obtain ⟨r,c,_,rfl⟩ := v.value h l u (show RowAt _ _ q from m)
    rw [index,snd_pair,snd_pair]
    exact c

end OrdinalRecursion.Splitting.LowPriority
