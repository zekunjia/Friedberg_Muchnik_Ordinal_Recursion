module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularMatchTests

namespace OrdinalRecursion.Splitting.RegularMatch

@[expose] public section

open Ordinal Order High Addresses Single

universe u
variable {β κ : Ordinal.{u}}

open Matched NativeRun Tame Eval

variable (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) (hk : κ ≤ projectum β)
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d e : Γ → Obj β}
  {t H R V L A P q Q r y x : Obj β}

theorem read_unique {u w : Obj β} (p : Pairing.Reads (projectum β) x y t)
    (s : Pairing.Reads (projectum β) x u w) : y = u := by
  obtain ⟨i,_,e,f,_⟩ := p
  obtain ⟨j,_,g,b,_⟩ := s
  obtain rfl := toZFSet_injective (e.trans g.symm)
  exact Subtype.ext (f.symm.trans b)

theorem layer_unique {b' : Obj β} (m : Layer h κ y t) (u : Layer h κ y b') : t = b' := by
  obtain ⟨_,_,_,_,_,_,_,_,_,p,q,r⟩ := m
  obtain ⟨_,_,_,_,_,_,_,_,_,p',q',r'⟩ := u
  obtain rfl := read_unique r r'
  obtain rfl := read_unique q q'
  exact read_unique p p'

def Protected (H R y : Obj β) :=
  ∃ w, Mem w H ∧ ∃ q, Cut (projectum β) q ∧ RowAt (snd (snd w)) q y ∧ ¬Mem q R

def Alive (h : IsSuccLimit β) (κ : Ordinal.{u}) (t H R y : Obj β) :=
  Domain h κ y ∧ (∀ w, Mem w H → Mem y (fst (snd w))) ∧
    ((∀ b, Mem b t → ¬ Layer h κ y b) ∨ Protected H R y)

def Blocked (H q y : Obj β) :=
  ∃ w, Mem w H ∧ ∃ r, Cut (projectum β) r ∧
    (Mem r q ∨ r = q) ∧ RowAt (snd (snd w)) r y

def Edge (H P L q y : Obj β) :=
  ¬ Blocked H q y ∧ Mem y L ∧ ∃ d, Mem d P ∧ fst d = q ∧
    Mem y (fst (snd d)) ∧ ¬ Mem y (field 1 (snd d)) ∧ Wide (meet (fst (snd d)) L)

noncomputable def square := productObj (carrier h l) (carrier h l)

include h l in
theorem bounded_protected (A : Term v a) (B : Term v b) (C : Term v c) :
    Bounded Mem v (fun w => Protected (a w) (b w) (c w)) := by
  have M := simple_snd (simple_snd (Term.last (v := v)).lift.simple)
  exact A.simple.bex ((Term.param (carrier h l)).simple.bex
    (((Eval.simple_pair Term.last.simple C.lift.lift.simple).mem M).conj (.neg (.mem .last B.lift.lift))))

include h l hk in
theorem bounded_alive (A : Term v a) (B : Term v b) (C : Term v c) (D : Term v d) :
    Bounded Mem v (fun w => Alive h κ (a w) (b w) (c w) (d w)) :=
  (bounded_domain h l hk D).conj
    ((B.simple.ball ((simple_fst (simple_snd Term.last.simple)).mem_term D.lift)).conj
      ((A.simple.ball (bounded_layer h l hk D.lift .last).neg).disj (bounded_protected h l B C D)))

include h l in
theorem bounded_block (A : Term v a) (B : Simple v b) (C : Simple v c) :
    Bounded Mem v (fun w => Blocked (a w) (b w) (c w)) := by
  have M := simple_snd (simple_snd (Term.last (v := v)).lift.simple)
  have r := Term.last (v := Bind v)
  exact A.simple.bex ((Term.param (carrier h l)).simple.bex
    (((r.simple.mem B.lift.lift).disj (r.simple.eq B.lift.lift)).conj
      ((Eval.simple_pair r.simple C.lift.lift).mem M)))

include h l in
theorem bounded_wide (W : Simple v a) : Bounded Mem v (fun w => Wide (a w)) :=
  (Term.param (carrier h l)).simple.ball
    (W.lift.bex (Bounded.mem .last (Term.last (v := v)).lift).neg)

include h l in
theorem bounded_edge (A : Term v a) (B : Term v b) (C : Simple v c) (D : Simple v d)
    (F : Simple v e) : Bounded Mem v (fun w => Edge (a w) (b w) (c w) (d w) (e w)) := by
  have u := Term.last (v := v)
  have w := simple_fst (simple_snd u.simple)
  have q := (simple_fst u.simple).eq D.lift
  have p := (F.lift.mem (simple_field 1 (simple_snd u.simple))).neg
  exact (bounded_block h l A D F).neg.conj ((F.mem C).conj
    (B.simple.bex (q.conj ((F.lift.mem w).conj (p.conj (bounded_wide h l (w.meet C.lift)))))))

noncomputable def liveSet (t H R : Obj β) :=
  (Bounded.separate (p := Alive h κ t H R)
    (bounded_alive h l hk (.param t) (.param H) (.param R) (.coord 0)) (carrier h l)).choose

theorem mem_liveSet : Mem y (liveSet h l hk t H R) ↔ Alive h κ t H R y :=
  ((Bounded.separate (p := Alive h κ t H R)
    (bounded_alive h l hk (.param t) (.param H) (.param R) (.coord 0)) (carrier h l)).choose_spec y).trans
      (and_iff_right_of_imp (fun e => within e.1))

theorem simple_live (A : Term v a) (B : Term v b) (C : Term v c) :
    Simple v (fun w => liveSet h l hk (a w) (b w) (c w)) :=
  (Term.param (carrier h l)).simple.of_filter (bounded_alive h l hk A.lift B.lift C.lift .last)
    (fun _ _ => (mem_liveSet h l hk).trans (and_iff_right_of_imp (fun e => within e.1)).symm)

noncomputable def edges (H P L : Obj β) :=
  (Bounded.separate (p := fun w => Edge H P L (fst w) (snd w))
    (bounded_edge h l (.param H) (.param P) (Term.param L).simple
      (simple_fst (Term.coord 0).simple) (simple_snd (Term.coord 0).simple)) (square h l)).choose

theorem mem_edges : Mem x (edges h l H P L) ↔
    Mem x (square h l) ∧ Edge H P L (fst x) (snd x) :=
  (Bounded.separate (p := fun w => Edge H P L (fst w) (snd w))
    (bounded_edge h l (.param H) (.param P) (Term.param L).simple
      (simple_fst (Term.coord 0).simple) (simple_snd (Term.coord 0).simple)) (square h l)).choose_spec x

theorem row_edges : RowAt (edges h l H P L) q y ↔
    (Cut (projectum β) q ∧ Cut (projectum β) y) ∧ Edge H P L q y := by
  rw [RowAt, mem_edges, fst_pair, snd_pair]
  apply and_congr_left
  intro _
  rw [square,productObj_iff]
  exact ⟨fun ⟨a,b,e,u,v⟩ => by obtain ⟨rfl,rfl⟩ := pair_eq.mp e; exact ⟨u,v⟩,
    fun ⟨a,b⟩ => ⟨_,_,rfl,a,b⟩⟩

theorem edges_sub : Greedy.Edges (edges h l H P L) :=
  fun _ m => ((mem_edges h l (x := objOfMem (y := edges h l H P L) m)).mp m).1

theorem simple_edges (A : Term v a) (B : Term v b) (C : Simple v c) :
    Simple v (fun w => edges h l (a w) (b w) (c w)) :=
  (Term.param (square h l)).simple.of_filter
    (bounded_edge h l A.lift B.lift C.lift (simple_fst Term.last.simple)
      (simple_snd Term.last.simple)) (fun _ _ => mem_edges h l)

end

end OrdinalRecursion.Splitting.RegularMatch
