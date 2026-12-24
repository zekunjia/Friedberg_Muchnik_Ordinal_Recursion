module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularMatchStage
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Splitting.RegularMatch

@[expose] public section

open Ordinal Order High Addresses Single

universe u
variable {β κ : Ordinal.{u}}

open Matched NativeRun Tame Eval

variable {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β} {hk : κ ≤ projectum β}
  {E U : Obj β → Obj β → Prop}

structure Engine (h : IsSuccLimit β) (_l : sigmaOneCof β < projectum β) (_hk : κ ≤ projectum β)
    (E U : Obj β → Obj β → Prop) where
  names : Presentation E
  requests : Obj β → Obj β → Prop
  releases : ObjRel3 β
  packets : Stages (fun d => ∃ q Q, d = Eval.pair q Q ∧ E q Q) requests
  notices : Approximates (fun z q => ∃ Q, E q Q ∧ U (snd z) (Eval.pair (fst z) Q)) releases

theorem engine (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (hk : κ ≤ projectum β)
    (e : Presentation E) (n : Native2 Mem U) : Nonempty (Engine h l hk E U) := by
  have a : Native2 Mem (fun z q => ∃ Q, E q Q ∧ U (snd z) (Eval.pair (fst z) Q)) := by
    have z := (@Term.coord (Obj β) 2 0).lift.simple
    exact ((e.native.apply (Term.coord 1).lift .last).conj (n.on_simple (simple_snd z)
      (simple_pair (simple_fst z) Term.last.simple))).ex
  obtain ⟨F,f⟩ := stages h e.native.pack_pairs
  obtain ⟨G,g⟩ := native_stages h a
  exact ⟨⟨e,F,G,f,g⟩⟩

namespace Engine

variable (D : Engine h l hk E U) {z t s H R V L A P q Q r y x M N W b i : Obj β}

def Next (z t H V : Obj β) :=
  ∃ P R B M, Fresh D.requests t P ∧ D.releases z t R ∧
    Choice h l (edges h l H P (liveSet h l hk t H R)) B M ∧ V = pair (liveSet h l hk t H R) M

theorem native : Native4 Mem D.Next := by
  have q := @Term.coord (Obj β) 4
  have P := (Term.last (v := coords (α := Obj β) 4)).lift.lift.lift
  have R := (Term.last (v := Bind (coords (α := Obj β) 4))).lift.lift
  have B := (Term.last (v := Bind (Bind (coords (α := Obj β) 4)))).lift
  have Z := (q 0).lift.lift.lift.lift
  have T := (q 1).lift.lift.lift.lift
  have G := (q 2).lift.lift.lift.lift
  have V := (q 3).lift.lift.lift.lift
  have L := simple_live h l hk T G R
  have A := simple_edges h l G P L
  have ok : Bounded Mem (Bind (Bind (Bind (Bind (coords 4)))))
      (fun w => Choice h l
        (edges h l (w.1.1.1.1 2) w.1.1.1.2
          (liveSet h l hk (w.1.1.1.1 1) (w.1.1.1.1 2) w.1.1.2)) w.1.2 w.2) := by
    refine (bounded_choice h l (.coord (n:=3) 0) (.coord 1) (.coord 2)).subst_simple
      (f := fun w : ((((Fin 4 → Obj β) × Obj β) × Obj β) × Obj β) × Obj β =>
      ![edges h l (w.1.1.1.1 2) w.1.1.1.2
          (liveSet h l hk (w.1.1.1.1 1) (w.1.1.1.1 2) w.1.1.2), w.1.2, w.2]) ?_
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact A
    · exact B.simple
    · exact Term.last.simple
  exact (((D.packets.fresh_native h).apply T P).conj ((D.notices.native.apply Z T R).conj
    (.matrix (ok.conj (V.simple.eq (simple_pair L Term.last.simple)))))).ex.ex.ex.ex

theorem single : NativeRun.Single D.Next := by
  rintro z t H g V V' ⟨P,R,B,M,e,f,u,rfl⟩ ⟨P',R',B',M',e',f',u',rfl⟩
  obtain rfl := (D.packets.fresh_total h _ g.2.1).unique e e'
  obtain rfl := (D.notices.total z t g.2.1).unique f f'
  rw [(u.unique h l u').2]

theorem total : NativeRun.Total D.Next := by
  intro z t H g
  obtain ⟨P,e,_⟩ := D.packets.fresh_total h _ g.2.1
  obtain ⟨R,r,_⟩ := D.notices.total z t g.2.1
  obtain ⟨B,M,ok⟩ := choice h l (edges h l H P (liveSet h l hk t H R))
  exact ⟨_,P,R,B,M,e,r,ok,rfl⟩

theorem values (z : Obj β) : TotalOn (sigmaOneCof β) (Value D.Next z) :=
  NativeRun.values h D.native D.single D.total z

theorem value_native : Native3 Mem (Value D.Next) := NativeRun.value_native h D.native

theorem time (v : Value D.Next z t V) : Cut (sigmaOneCof β) t := v.choose_spec.1.2.1

theorem unpack (v : Value D.Next z t V) :
    ∃ H P R B, Valid D.Next z t H ∧ Fresh D.requests t P ∧ D.releases z t R ∧
      fst V = liveSet h l hk t H R ∧ Choice h l (edges h l H P (fst V)) B (snd V) := by
  obtain ⟨H,g,P,R,B,M,e,r,m,rfl⟩ := v
  exact ⟨H,P,R,B,g,e,r,fst_pair _ _,by rw [fst_pair,snd_pair]; exact m⟩

theorem in_history (u : Valid D.Next z t H) (m : Mem s t) (v : Value D.Next z s V) :
    Mem (pair s V) H :=
  ((u.exact D.single) _).mpr ⟨_,m,_,v,rfl⟩

theorem earlier (hs : Mem s t) (v : Value D.Next z t V) (b : Value D.Next z s W) :
    (fst V).val ⊆ (fst W).val := by
  obtain ⟨H,_,_,_,g,_,_,eq,_⟩ := D.unpack v
  rw [eq]
  intro y m
  have a := (mem_liveSet h l hk (y:=objOfMem (y := liveSet h l hk t H _) m)).mp m
  have u := a.2.1 _ (D.in_history g hs b)
  rw [snd_pair] at u
  exact u

theorem domain (v : Value D.Next z t V) (m : Mem y (fst V)) : Domain h κ y := by
  obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := D.unpack v
  rw [eq] at m
  exact ((mem_liveSet h l hk).mp m).1

theorem layers (v : Value D.Next z t V) (e : Layer h κ y b) (nt : ¬Mem b t) :
    Mem y (fst V) := by
  induction t using WellFounded.induction
      (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf) generalizing V with
  | h t ih =>
    obtain ⟨H,_,_,_,g,_,_,eq,_⟩ := D.unpack v
    rw [eq,mem_liveSet]
    refine ⟨⟨b,e.1,e⟩,?_,.inl ?_⟩
    · intro w hw
      obtain ⟨s,c,W,u,rfl⟩ := ((g.exact D.single) w).mp hw
      rw [snd_pair]
      exact ih s c u fun m => nt (((ZFSet.isOrdinal_toZFSet _).mem g.2.1).isTransitive.mem_trans m c)
    · intro u hu p
      exact nt (layer_unique h p e ▸ hu)

def Lives (z i t X : Obj β) := ∃ V, Value D.Next (pair i z) t V ∧ X = fst V

theorem live : Live h κ D.Lives := by
  constructor
  · have c := @Term.coord (Obj β) 4
    exact ((D.value_native.on_simple (simple_pair (c 1).lift.simple (c 0).lift.simple)
      (c 2).lift.simple Term.last.simple).conj
      (.matrix ((c 3).lift.simple.eq (simple_fst Term.last.simple)))).ex
  · intro z i t c
    obtain ⟨V,v,_⟩ := D.values (pair i z) t c
    refine ⟨_,⟨V,v,rfl⟩,?_⟩
    rintro _ ⟨W,b,rfl⟩
    rw [b.unique D.single v]
  · rintro _ _ _ _ ⟨_,v,_⟩
    exact D.time v
  · rintro _ _ _ _ ⟨_,v,rfl⟩ _ m
    exact D.domain v m
  · rintro _ _ _ _ _ _ ⟨_,v,rfl⟩ ⟨_,w,rfl⟩ m
    exact D.earlier m w v
  · rintro _ _ _ _ ⟨_,v,rfl⟩ _ _ e nt
    exact D.layers v e nt

end Engine

end

end OrdinalRecursion.Splitting.RegularMatch
