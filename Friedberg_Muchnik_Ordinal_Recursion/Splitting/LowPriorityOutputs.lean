module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityTotal

@[expose] public section

namespace OrdinalRecursion.Splitting.LowPriority.Setup

open Ordinal Order High Decision Single Addresses Eval Schedule Approximation Splitting.Priority

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  (d : Setup h l) {n G H z a C p Y U w y i j W b t X r k u : Obj β}

noncomputable abbrev step := Step h l d.D d.B d.E d.L d.J d.a d.z
noncomputable abbrev pass := NameRule.Pass (RecordRule.ByName d.E d.M) (source h l)
noncomputable abbrev record := RecordRule.Record (source h l) d.E d.M

def Recorded (n a : Obj β) :=
  Mem a (pool h l) ∧ (a ≠ (ops h).empty → snd a ≠ (ops h).empty → ∀ U X,
    d.E (fst (snd (snd a))) U → d.L d.z (fst (snd a)) (snd (snd (snd a))) X →
      ¬d.D.big (meet (meet (tail h l n) U) X))

def Output (n H C : Obj β) :=
  C = blank h (ops h).empty ∨ ∃ u i W j, Bit h i ∧ (∀ y, Mem y W → Domain h (kappa β) y) ∧
    (∀ r, Mem r j → ∀ x, Mem x W → Mem x (tail h l r)) ∧
    d.Recorded n u ∧ Request h d.a n H i j W u C

theorem in_pool_time (x : Obj β) (p : Cut (kappa β) x) : Mem x (pool h l) :=
  in_pool h l (toZFSet_subset_toZFSet_iff.mpr (kappa_spec h).1 p)

theorem zero_pool : Mem (zeroObj h) (pool h l) :=
  in_pool h l ((cut_point h _).mpr (projectum_limit h).pos)

theorem empty_pool : Mem (ops h).empty (pool h l) := by
  rw [show (ops h).empty = zeroObj h from Single.eq_zero_of_none h (ops h).empty_spec]
  exact zero_pool

theorem empty_recorded : d.Recorded n (ops h).empty := ⟨empty_pool,fun e => (e rfl).elim⟩

theorem reset_recorded (c : Cut (tau β) k) (f : d.B.F k n y) :
    d.Recorded n (reset h k y) := by
  have a := in_pool_time (h := h) (l := l) k
    (toZFSet_subset_toZFSet_iff.mpr (Approximation.bound h) c)
  have u := in_pool_time (h := h) (l := l) y
    (toZFSet_subset_toZFSet_iff.mpr d.short (d.small _ _ _ f))
  exact ⟨pool_pair h l (pool_pair h l (pool_pair h l a empty_pool) u) empty_pool,
    fun _ e => (e (snd_pair _ _)).elim⟩

theorem event_recorded {v : Obj β}
    (c : Cut (tau β) (fst (fst Y))) (f : d.B.F (fst (fst Y)) n y)
    (m : Permit h d.B y Y p v) (q : Ready h l d.E G H p Y U w)
    (e : d.E b U) (v : d.L d.z (fst p) t X) (s : ¬ d.D.big (meet (meet (tail h l n) U) X)) :
    d.Recorded n (event p Y (pair b t)) := by
  have a := in_pool_time (h := h) (l := l) _
    (toZFSet_subset_toZFSet_iff.mpr (Approximation.bound h) c)
  have u := in_pool_time (h := h) (l := l) _
    (toZFSet_subset_toZFSet_iff.mpr d.short ((d.small _ _ _ f).of_mem m.2.1))
  have k : Mem (fst Y) (pool h l) := m.1.symm ▸ pool_pair h l a u
  have r : Mem Y (pool h l) := q.1.symm ▸ pool_pair h l k (in_pool_time _ q.2.1.1)
  have i : Mem (fst p) (pool h l) := by
    rcases q.2.2.2.1 with g|g
    · rw [g]; exact zero_pool
    · rw [g]
      exact in_pool h l ((cut_point h _).mpr ((projectum_limit h).succ_lt (projectum_limit h).pos))
  have ct := d.solution.live.time _ _ _ _ v
  have bt := in_pool h l (toZFSet_subset_toZFSet_iff.mpr l.le ct)
  refine ⟨pool_pair h l r (pool_pair h l i (pool_pair h l
    (in_pool h l (d.names.list.domain _ _ e)) bt)),?_⟩
  simp only [event,fst_pair,snd_pair]
  intro _ _ V Z g r
  obtain rfl := d.names.list.single _ _ _ e g
  obtain rfl := (d.solution.live.total _ _ _ ct).unique v r
  exact s

theorem cancel_output (b : Bit h i) (r : d.Recorded n u)
    (p : Cancel h l d.a n H k i u C) : d.Output n H C := by
  obtain ⟨j,r',_,_,e⟩ := p
  refine .inr ⟨u,i,_,j,b,fun _ m => ((mem_block h l).mp m).domain,?_,r,e⟩
  intro t m x y
  have c := (mem_block h l).mp y
  exact (mem_tail h l).mpr ⟨k,c.1,j,c.2.1,r',c.2.2.1,c,m⟩

theorem output (p : d.step n G H C) : d.Output n H C := by
  obtain ⟨x,_,⟨_,rfl⟩|⟨c,y,g,⟨_,u⟩|⟨_,⟨q,m,s⟩|⟨_,rfl⟩⟩⟩⟩ := p
  · exact .inl rfl
  · exact d.cancel_output (.inl rfl) (d.reset_recorded c g) u
  · rcases s with ⟨i,b,t,X,k,_,e,v,r,p⟩|⟨_,a⟩
    · exact d.cancel_output k (d.event_recorded c g q m e v r) p
    refine .inr ⟨_,_,_,n,m.2.2.2.1,?_,?_,d.empty_recorded,a⟩
    · intro x z
      obtain ⟨_,_,_,_,_,_,g,_⟩ := (mem_tail h l).mp (mem_meet.mp z).1
      exact g.domain
    · intro r v x z
      obtain ⟨k,b,j,t,y,u,o,s⟩ := (mem_tail h l).mp (mem_meet.mp z).1
      exact (mem_tail h l).mpr ⟨k,b,j,t,y,u,o,
        ((ZFSet.isOrdinal_toZFSet _).mem t).isTransitive.mem_trans v s⟩
  · exact .inl rfl

theorem saved (p : d.step n G H C) : d.Recorded n (fst C) := by
  rcases d.output p with rfl|⟨_,_,_,_,_,_,_,e,_,_,rfl⟩
  · rw [blank,fst_pair]; exact d.empty_recorded
  · rw [quintuple,fst_pair]; exact e

theorem permits (p : d.step n G H C) (past : Past n H)
    (old : ∀ z, Mem z H → d.Recorded (fst z) (data z)) :
    Allowed h d.D d.E d.L d.z C := by
  rcases d.output p with rfl|⟨v,i,W,j,bit,dom,high,_,F,entries,rfl⟩
  · exact .inl ⟨_,rfl⟩
  refine .inr ⟨_,_,_,_,_,rfl,⟨bit.mem h,dom,entries.1⟩,past.time,?_⟩
  intro k b t U X m q e g
  obtain ⟨r,u,_⟩ := past.rows k m
  let z := pair k r
  have w : Mem z H := u
  have eq : fst z = k := fst_pair _ _
  rw [←eq] at q
  rcases entries.value h w q with ⟨⟨a,s,l',_⟩,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  · subst i
    apply mt (d.D.upward ?_ ?_) ((old z w).2 a.1 a.2 U X e g)
    · intro x y
      let v := objOfMem (y := meet (meet W U) X) y
      obtain ⟨m,p⟩ := mem_meet.mp (show Mem v (meet (meet W U) X) from y)
      obtain ⟨f,o⟩ := mem_meet.mp m
      exact mem_meet.mpr ⟨mem_meet.mpr ⟨high _ l' v f,o⟩,p⟩
    · intro x m
      exact RegularMatch.within (d.solution.live.domain _ _ _ _ g _
        (mem_meet.mp (show Mem (objOfMem m) _ from m)).2)
  · obtain rfl := d.names.list.single _ _ _ e d.empty
    exact d.D.empty _ fun y m => mem_not_zero h y (mem_meet.mp (mem_meet.mp m).1).2

theorem prior_of_pass {a : StrictCofinalityIndex β} (e : d.pass (obj h a) G) :
    Prior d.E G i X ↔ Mem i (obj h a) ∧ d.record i X := by
  have ex := e.exact h d.solution.rule a.property.le (a.property.trans_le (cap h))
  constructor
  · rintro ⟨k,r,v⟩
    obtain ⟨m,t⟩ := (ex i k).mp r
    exact ⟨m,k,t,v⟩
  · rintro ⟨m,k,t,v⟩
    exact ⟨k,(ex i k).mpr ⟨m,t⟩,v⟩

theorem single (m : d.record n X) (q : d.record n Y) : X = Y :=
  RecordRule.unique h d.names _ d.solution.rule _ _ _ m q

theorem has_step (m : d.record n X) :
    ∃ G H C s Y w, d.pass n G ∧ View h l d.E (Project h) n G H ∧
      d.step n G H C ∧ X = pairTriple C s Y w ∧ d.M n G X ∧
      (∀ u, C = blank h u → Y = zeroObj h) := by
  obtain ⟨k,⟨_,G,g,x,p,v⟩,r⟩ := m
  obtain rfl := d.names.list.single _ _ _ p r
  obtain ⟨C,s,Y,w,t,u,y⟩ := d.solution.shape _ _ _ v
  obtain ⟨_,H,e,j⟩ := d.agrees _ _ _ u
  exact ⟨G,H,C,s,Y,w,g,e,j,t,v,fun a c => (y a c).2⟩

theorem cut_record (v : d.record n X) : Cut (kappa β) n := by
  obtain ⟨_,a,_⟩ := v
  exact a.1

theorem projection_exists (v : d.record n X) :
    ∃ m, Mem m (pool h l) ∧ Project h X m := by
  have c := d.cut_record v
  obtain ⟨G,H,C,s,Y,w,g,_,t,rfl,m,b⟩ := d.has_step v
  have r : ∃ j, OnRow h Y j := by
    by_cases p : Y = zeroObj h
    · subst Y
      exact ⟨_,obj_cut h (start h), fun _ => rfl,fun x a => (mem_not_zero h x a).elim⟩
    rcases d.output t with rfl|⟨u,i,W,j,_,_,_,_,F,_,rfl⟩
    · exact (p (b _ rfl)).elim
    obtain ⟨j,c,t⟩ := (d.solution.answer _ _ _ _ _ _ _ _ _ _ c g m).row p
    exact ⟨j,c,fun e => (p e).elim,t⟩
  obtain ⟨j,q⟩ := r
  exact ⟨_,pool_pair h l (d.saved t).1 (in_pool_time _ q.1),
    (project_iff h).mpr ⟨j,q,rfl⟩⟩

end OrdinalRecursion.Splitting.LowPriority.Setup
