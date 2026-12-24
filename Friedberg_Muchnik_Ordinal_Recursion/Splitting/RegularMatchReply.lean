module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularMatchRelease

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

noncomputable def answers (q V : Obj β) :=
  (Bounded.separate (p := RowAt (snd V) q)
    (Bounded.rowAt (.param _) (.param q) (.coord 0)) (fst V)).choose

theorem mem_answers : Mem y (answers q V) ↔ Mem y (fst V) ∧ RowAt (snd V) q y :=
  (Bounded.separate (p := RowAt (snd V) q)
    (Bounded.rowAt (.param _) (.param q) (.coord 0)) (fst V)).choose_spec y

theorem simple_answers {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b : Γ → Obj β}
    (A : Simple v a) (B : Simple v b) :
    Simple v (fun w => answers (a w) (b w)) :=
  (simple_fst B).of_filter
    ((simple_pair A.lift Term.last.simple).mem (simple_snd B.lift)) (fun _ _ => mem_answers)

def Reply (z Q R : Obj β) :=
  ∃ q t V, E q Q ∧ D.First t q Q ∧ Value D.Next z t V ∧ R = pair t (answers q V)

theorem reply_native : Native3 Mem D.Reply := by
  have c := @Term.coord (Obj β) 3
  have q := (Term.last (v := coords (α := Obj β) 3)).lift.lift
  have t := (Term.last (v := Bind (coords (α := Obj β) 3))).lift
  have v := Term.last (v := Bind (Bind (coords (α := Obj β) 3)))
  have eq := (c 2).lift.lift.lift.simple.eq (simple_pair t.simple (simple_answers q.simple v.simple))
  exact ((D.names.native.apply q (c 1).lift.lift.lift).conj
    ((D.first_native.apply t q (c 1).lift.lift.lift).conj
      ((D.value_native.apply (c 0).lift.lift.lift t v).conj (.matrix eq)))).ex.ex.ex

theorem reply_total (z Q : Obj β) : ∃! R, D.Reply z Q R := by
  obtain ⟨q,e,_⟩ := D.names.inverse Q
  obtain ⟨t,a,_⟩ := D.first e
  obtain ⟨V,v,_⟩ := D.values z t (D.first_info a).1
  refine ⟨_,⟨q,t,V,e,a,v,rfl⟩,?_⟩
  rintro _ ⟨k,s,Y,m,p,u,rfl⟩
  obtain rfl := (D.names.inverse Q).unique e m
  obtain rfl := (D.first e).unique a p
  obtain rfl := v.unique D.single u
  rfl

theorem reply_info (u : D.Reply z Q R) : ∃ q V, E q Q ∧ D.First (fst R) q Q ∧
    Value D.Next z (fst R) V ∧ ∀ y, Mem y (snd R) ↔ D.Hit z (fst R) q y := by
  obtain ⟨q,t,V,e,p,v,rfl⟩ := u
  rw [fst_pair,snd_pair]
  refine ⟨_,_,e,p,v,fun y => mem_answers.trans ?_⟩
  constructor
  · exact fun m => ⟨V,v,m.2⟩
  · intro b
    have m := (D.edge v b).1
    obtain ⟨V',v',r⟩ := b
    obtain rfl := v.unique D.single v'
    exact ⟨m,r⟩

theorem reply_exact (u : D.Reply z Q R) (eq : E q Q) (b : D.Hit z t q y) :
    Mem y (snd R) := by
  obtain ⟨k,_,u,a,_,r⟩ := D.reply_info u
  obtain rfl := (D.names.inverse Q).unique u eq
  obtain ⟨Q',a'⟩ := D.hit_first b
  obtain rfl := D.names.list.single _ _ _ eq (D.first_info a').2
  obtain rfl := (D.first eq).unique a a'
  exact (r y).mpr b

theorem answer (hd : projectumCof β = projectum β)
    (u : D.Reply (pair i z) Q R) (never : ¬ U z (pair i Q))
    {ν B : Obj β} (cut : Cut (projectum β) (field 1 Q))
    (ok : RequestOK h κ i (fst Q) ν B)
    (limit : Limits E D.Lives z i (fst Q) ν B (field 1 Q)) :
    Answer h κ E D.Lives z i (fst Q) ν B (fst R) (snd R) := by
  obtain ⟨q,V,e,f,v,a⟩ := D.reply_info u
  have inside (y) (m : Mem y (snd R)) :
      Mem y (fst Q) ∧ ¬Mem y (field 1 Q) ∧ Wide (meet (fst Q) (fst V)) := by
    obtain ⟨_,Q',p,b⟩ := D.edge v ((a y).mp m)
    obtain rfl := D.names.list.single _ _ _ (D.first_info p).2 e
    exact b
  have single (x y) (m : Mem x (snd R)) (n : Mem y (snd R)) :=
    D.hit_single ((a x).mp m) ((a y).mp n)
  have choose (w : snd R ≠ zeroObj h) : ∃ y, Mem y (snd R) := by
    by_contra! no
    exact w (obj_ext fun x => iff_of_false (no x) (mem_not_zero h x))
  have live (y t X) (m : Mem y (snd R)) (s : D.Lives z i t X) : Mem y X := by
    obtain ⟨T,b,rfl⟩ := s
    refine D.survives ((a y).mp m) ?_ b
    rintro ⟨Q',e',r⟩
    rw [snd_pair,fst_pair,D.names.list.single _ _ _ e' e] at r
    exact never r
  refine ⟨D.time v,fun _ m => (inside (objOfMem (y:=snd R) m) m).1,?_,single,?_,?_,?_,?_⟩
  · exact fun _ s _ m => live (objOfMem (y:=snd R) m) _ _ m s
  · intro w
    obtain ⟨y,m,_⟩ := w _ cut
    obtain ⟨j,c,eq⟩ := (cut_iff h (projectum_le h) y).mp (within (ok.2.1 y (inside y m).1))
    have c' := (projectum_limit h).succ_lt c
    obtain ⟨x,r,b⟩ := w _ ((cut_point h (c'.trans_le (projectum_le h))).mpr c')
    rw [single x y r m,eq] at b
    exact b ((point_mem h _ _).mpr (lt_succ _))
  · rintro _ ⟨V',v',rfl⟩
    obtain rfl := v.unique D.single v'
    constructor
    · intro eq wide
      obtain ⟨y,b⟩ := D.assigned hd f v cut wide
      exact mem_not_zero h y (eq ▸ (a y).mpr b)
    · intro n
      by_contra bad
      obtain ⟨y,m⟩ := choose bad
      exact n (inside y m).2.2
  · intro j k t X m g p y my d
    obtain ⟨T,s,_⟩ := D.live.total z i t (g.cuts ok.2.2).2.2
    exact (inside y my).2.1 (limit j k t X T m g p s y (mem_meet.mpr
      ⟨mem_meet.mpr ⟨(inside y my).1,d⟩,live y _ _ my s⟩))
  · intro w
    obtain ⟨y,m⟩ := choose w
    obtain ⟨b,hb,_,r,hr,p⟩ := ok.2.1 y (inside y m).1
    exact ⟨r,hr,fun x g => single y x m g ▸ (show Row h κ y r from ⟨hr,b,hb,p⟩)⟩

end Engine

end

end OrdinalRecursion.Splitting.RegularMatch
