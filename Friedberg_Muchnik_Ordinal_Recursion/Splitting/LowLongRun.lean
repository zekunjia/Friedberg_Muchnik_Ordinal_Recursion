module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongInstruction
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularBatchTransfer
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityTotal

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal High Eval Schedule LowPriority

universe u

open Chart Decision Approximation
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}

structure Run (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) where
  C : Chart h l
  E : Obj β → Obj β → Prop
  F : Tests h
  rq : ObjRel5 β
  rs : ObjRel5 β
  J : ObjRel3 β
  M : ObjRel3 β
  z : Obj β
  P : ObjRel4 β
  A : Obj β → Obj β → Prop
  complete : Complete C.L
  extra : ∀ r, C.L.Valid r → C.L.Code r → Mem r C.L.extra → ∀ n, C.Active (C.D.bound l n) r
  names : Presentation E
  pg : C.Programs rq rs
  solution : Machine h l E rq rs F P z A M J
  agrees : ∀ n G B, P z n G B → C.Instruction F E z n G B
  total : ∀ n G, (∃ B, C.Instruction F E z n G B) → ∃ B, P z n G B

theorem run_exists (d : Chart h l) (t : Complete d.L)
    (p : ∀ r, d.L.Valid r → d.L.Code r → Mem r d.L.extra → ∀ n, d.Active (d.D.bound l n) r)
    {rq rs : ObjRel5 β} (c : d.Programs rq rs) : Nonempty (Run h l) := by
  obtain ⟨E,e⟩ := presentation h l.le
  obtain ⟨F,f⟩ := exists_batch h l d.D.long e c.ok
  obtain ⟨P,m,g,q⟩ := LowPriority.select h (d.strict F e)
  obtain ⟨z,A,M,J,r⟩ := f P m
  exact ⟨d,E,F,rq,rs,J,M,z,P,A,t,p,e,c,r,g z,q z⟩

namespace Run

variable (d : Run h l) {n i X Y G : Obj β}

noncomputable abbrev pass := NameRule.Pass (RecordRule.ByName d.E d.M) (source h l)
noncomputable abbrev record := RecordRule.Record (source h l) d.E d.M

theorem prior_of_pass {a : StrictCofinalityIndex β} (e : d.pass (obj h a) G) :
    Single.Prior d.E G i X ↔ Mem i (obj h a) ∧ d.record i X := by
  have ex := e.exact h d.solution.rule a.property.le (a.property.trans_le (cap h))
  constructor
  · rintro ⟨k,r,v⟩
    obtain ⟨m,t⟩ := (ex i k).mp r
    exact ⟨m,k,t,v⟩
  · rintro ⟨m,k,t,v⟩
    exact ⟨k,(ex i k).mpr ⟨m,t⟩,v⟩

theorem single (m : d.record n X) (q : d.record n Y) : X = Y :=
  RecordRule.unique h d.names _ d.solution.rule _ _ _ m q

theorem pass_exists (a : StrictCofinalityIndex β) (old : ∀ i, Mem i (obj h a) → ∃ X, d.record i X) :
    ∃ G, d.pass (obj h a) G := by
  have q := d.solution.rule
  let P := NameRule.At (RecordRule.ByName d.E d.M) (source h l)
  have tot : TotalOn a.val P := by
    intro x m
    obtain ⟨_,y,u,_⟩ := old x m
    exact ⟨y,u,fun _ v => q.at_single h v u⟩
  have cod : ∀ i k, P i k → Cut (projectum β) k := by
    rintro i k ⟨_,F,_,t⟩
    exact q.below i F k t
  obtain ⟨G,g,_⟩ := Transfinite.short_exact h a.property (q.at_strict h (source h l))
    tot (D := obj h a) rfl (.inr (fun _ _ _ t => cod _ _ t))
  refine ⟨G,⟨?_,?_⟩,?_⟩
  · intro x m
    obtain ⟨i,c,y,v,rfl⟩ := (g x).mp m
    exact ⟨i,c,y,cod i y v,rfl⟩
  · intro i m
    obtain ⟨y,u,_⟩ := tot i m
    exact ⟨y,cod _ _ u,(Scale.exact_row g).mpr ⟨m,u⟩⟩
  · intro i k r
    obtain ⟨t,_,F,ok,step⟩ := (Scale.exact_row g).mp r
    obtain ⟨j,rfl⟩ := of_cut h ((obj_cut h a).of_mem t)
    have eq : cut (obj h j) G = F := by
      refine Eq.trans (Decision.cut_eq ?_) ok.1.1.cut_eq
      intro z hz y
      rw [Scale.exact_row g, ok.exact h q j.property.le (j.property.trans_le (cap h))]
      exact (and_iff_right (((ZFSet.isOrdinal_toZFSet _).mem (obj_cut h a)).isTransitive.mem_trans hz t)).trans
        (and_iff_right (show Cut j.val z from hz)).symm
    rw [eq]
    exact step

theorem at_all (a : StrictCofinalityIndex β) : ∃ X, d.record (obj h a) X := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have m : ∀ i, Mem i (obj h a) → ∃ X, d.record i X := by
      intro i t
      obtain ⟨j,rfl⟩ := of_cut h ((obj_cut h a).of_mem t)
      exact ih j ((obj_mem h _ _).mp t)
    obtain ⟨G,g⟩ := d.pass_exists a m
    have gn : RegularBatch.Names h l (obj h a) G :=
      ⟨obj_cut h a,g.1.1,g.1.2,fun _ _ _ u v => d.solution.rule.single _ _ _ _ (g.2 _ _ u) (g.2 _ _ v)⟩
    obtain ⟨B,p⟩ := d.total (obj h a) G (d.C.total d.F d.names a d.z G)
    obtain ⟨X,t⟩ := (d.solution.step _ _ gn).mpr ⟨_,p,d.C.prepared (d.agrees _ _ _ p)⟩
    obtain ⟨k,c⟩ := d.names.list.onto X
    exact ⟨X,k,⟨obj_cut h a,G,g,X,c,t⟩,c⟩

structure Step (d : Run h l) (a : StrictCofinalityIndex β) where
  G : Obj β
  B : Obj β
  r : Obj β
  χ : Obj β
  K : Obj β
  S : Obj β
  w : Obj β
  pass : d.pass (obj h a) G
  test : d.C.Instruction d.F d.E d.z (obj h a) G B
  record : d.record (obj h a) (Batch.record B r χ K S w)
  installed : d.M (obj h a) G (Batch.record B r χ K S w)
  short : Cut (kappa β) r

theorem step_exists (a : StrictCofinalityIndex β) : Nonempty (Step d a) := by
  obtain ⟨X,t⟩ := d.at_all a
  obtain ⟨k,⟨_,G,g,x,p,v⟩,r⟩ := t
  have e := d.names.list.single _ _ _ p r
  subst X
  obtain ⟨B,m,c,j,s,w,y,u,_,q⟩ := d.solution.shape _ _ _ v
  subst x
  exact ⟨G,B,m,c,j,s,w,g,d.agrees _ _ _ u,⟨k,⟨obj_cut h a,G,g,_,p,v⟩,p⟩,v,q⟩

noncomputable def step (a : StrictCofinalityIndex β) := Classical.choice (d.step_exists a)
noncomputable def f (a : StrictCofinalityIndex β) := snd (d.step a).B
noncomputable def r (a : StrictCofinalityIndex β) := (d.step a).r
noncomputable def entry (a : StrictCofinalityIndex β) :=
  let s := d.step a
  Batch.record s.B s.r s.χ s.K s.S s.w

theorem strict : StrictGraph Mem d.record :=
  RecordRule.strict h d.names _ d.solution.rule

end Run

end OrdinalRecursion.Splitting.LowLong
