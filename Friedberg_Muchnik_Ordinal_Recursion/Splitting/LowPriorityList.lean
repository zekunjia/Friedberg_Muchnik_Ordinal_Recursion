module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityClock

@[expose] public section

namespace OrdinalRecursion.Splitting.LowPriority

open Ordinal Order High Decision Single Addresses Eval Schedule Approximation Splitting.Priority

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  {x y a b k j r s t m n X Y H i z B G : Obj β}

noncomputable def side (z : Obj β) := fst (snd (data z))
noncomputable def label (z : Obj β) := fst (snd (snd (data z)))
noncomputable def layer (z : Obj β) := snd (snd (snd (data z)))

def Protect (i j z : Obj β) := RealAction h z ∧ side z = i ∧ Mem (fst z) j ∧
  Cut (projectum β) (label z) ∧ Cut (sigmaOneCof β) (layer z)

def Uses (a i j z b t : Obj β) := (Protect h i j z ∧ b = label z ∧ t = layer z) ∨
  (¬Protect h i j z ∧ b = a ∧ t = zeroObj h)

def Entries (a i j n H B : Obj β) := ListOK n B ∧ ∀ z, Mem z H →
  ((Protect h i j z → TripleAt B (fst z) (label z) (layer z)) ∧
   (¬Protect h i j z → TripleAt B (fst z) a (zeroObj h)))

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {u w c d e f : Γ → Obj β}

include l in
theorem protect_test (a : Simple v u) (b : Simple v w) (p : Simple v c) :
    Bounded Mem v (fun x => Protect h (u x) (w x) (c x)) := by
  have r := simple_snd (simple_data p)
  have l' := simple_fst (simple_snd r)
  have t := simple_snd (simple_snd r)
  exact (bounded_real h p).conj (((simple_fst r).eq a).conj (((simple_fst p).mem b).conj
    ((l'.mem (Term.param (source h l)).simple).conj
      (t.mem (Term.param (point h (l.trans (Matched.proper h l)))).simple))))

include l in
theorem entries_test (a : Simple v u) (i : Simple v w) (j : Simple v c) (n : Term v d)
    (H : Simple v e) (B : Term v f) :
    Bounded Mem v (fun x => Entries h (u x) (w x) (c x) (d x) (e x) (f x)) := by
  have z := (Term.last (v := v)).simple
  have r := simple_snd (simple_snd (simple_data z))
  have p := protect_test h l i.lift j.lift z
  have t := (simple_triple (simple_fst z) (simple_fst r) (simple_snd r)).mem B.lift.simple
  have y := (simple_triple (simple_fst z) a.lift (Term.param (zeroObj h)).simple).mem B.lift.simple
  exact (RegularMatch.bounded_list h l n B).conj (H.ball ((p.implies t).conj (p.neg.implies y)))

theorem Entries.value (p : Entries h a i j n H B) (m : Mem z H)
    (u : TripleAt B (fst z) b t) : Uses h a i j z b t := by
  by_cases g : Protect h i j z
  · exact .inl ⟨g,u.unique p.1 ((p.2 _ m).1 g)⟩
  · exact .inr ⟨g,u.unique p.1 ((p.2 _ m).2 g)⟩

include l in
theorem entries_exists (a' : Cut (projectum β) a) (p : Past n H) (i j : Obj β) :
    ∃ B, Entries h a i j n H B := by
  let R z := ∃ r, Mem r H ∧
    ((Protect h i j r ∧ z = triple (fst r) (label r) (layer r)) ∨
    (¬ Protect h i j r ∧ z = triple (fst r) a (zeroObj h)))
  have br : Bounded Mem (coords 1) (fun w => R (w 0)) := by
    have z := (@Term.coord (Obj β) 1 0).lift.simple
    have t := (Term.last (v := coords (α := Obj β) 1)).simple
    have b := protect_test h l (Term.param i).simple (Term.param j).simple t
    have y := simple_snd (simple_snd (simple_data t))
    have e := z.eq (simple_triple (simple_fst t) (simple_fst y) (simple_snd y))
    have g := z.eq (simple_triple (simple_fst t) (Term.param a).simple (Term.param (zeroObj h)).simple)
    exact (Term.param H).simple.bex ((b.conj e).disj (b.neg.conj g))
  let T := point h (l.trans (Matched.proper h l))
  have zc : Cut (sigmaOneCof β) (zeroObj h) := (cut_point h _).mpr (sigmaOneCof_limit h).pos
  obtain ⟨B,g⟩ := Bounded.separate (p := R) br (productObj n (productObj (source h l) T))
  have good (r) (m : Mem r H) :
      (Protect h i j r → TripleAt B (fst r) (label r) (layer r)) ∧
      (¬Protect h i j r → TripleAt B (fst r) a (zeroObj h)) := by
    refine ⟨fun b => (g _).mpr ⟨?_,r,m,.inl ⟨b,rfl⟩⟩,fun b =>
      (g _).mpr ⟨?_,r,m,.inr ⟨b,rfl⟩⟩⟩
    · exact productObj_iff.mpr ⟨_,_,rfl,p.domain r m,
        productObj_iff.mpr ⟨_,_,rfl,b.2.2.2⟩⟩
    · exact productObj_iff.mpr ⟨_,_,rfl,p.domain r m,productObj_iff.mpr ⟨_,_,rfl,a',zc⟩⟩
  have sub : Cut (projectum β) n :=
    toZFSet_subset_toZFSet_iff.mpr (kappa_spec h).1 p.time
  refine ⟨B,⟨sub,?_,?_,?_⟩,good⟩
  · intro z m
    obtain ⟨_,r,g,b⟩ := (g _).mp m
    rcases b with ⟨v,rfl⟩|⟨_,rfl⟩
    · exact ⟨_,p.domain _ g,_,v.2.2.2.1,_,v.2.2.2.2,rfl⟩
    · exact ⟨_,p.domain _ g,_,a',_,zc,rfl⟩
  · intro x m
    obtain ⟨u,v,_⟩ := p.rows x m
    have q := good (pair x u) v
    rw [fst_pair] at q
    by_cases c : Protect h i j (pair x u)
    · exact ⟨_,c.2.2.2.1,_,c.2.2.2.2,q.1 c⟩
    exact ⟨a,a',_,zc,q.2 c⟩
  · intro x m b _ t _ c _ y _ e f
    obtain ⟨u,v,o⟩ := p.rows x m
    have q (b t) (d : TripleAt B x b t) : Uses h a i j (pair x u) b t := by
      obtain ⟨_,r,m',z⟩ := (g _).mp d
      have w : x = fst r := z.elim (fun b => (pair_eq.mp b.2).1) (fun b => (pair_eq.mp b.2).1)
      have e : r = pair x u := by
        obtain rfl := w
        have k := o (snd r) (show Mem (pair (fst r) (snd r)) H from p.proper r m' ▸ m')
        exact (p.proper r m').trans (congrArg _ k)
      subst r
      exact z.imp (fun d => ⟨d.1,pair_eq.mp (pair_eq.mp d.2).2⟩)
        (fun d => ⟨d.1,pair_eq.mp (pair_eq.mp d.2).2⟩)
    rcases q b t e with ⟨u,rfl,rfl⟩|⟨u,rfl,rfl⟩
    · rcases q c y f with ⟨_,rfl,rfl⟩|⟨w,_⟩
      · exact ⟨rfl,rfl⟩
      exact (w u).elim
    · rcases q c y f with ⟨w,_⟩|⟨_,rfl,rfl⟩
      · exact (u w).elim
      exact ⟨rfl,rfl⟩

end OrdinalRecursion.Splitting.LowPriority
