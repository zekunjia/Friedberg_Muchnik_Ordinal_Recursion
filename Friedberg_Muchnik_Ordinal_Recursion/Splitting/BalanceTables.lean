module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ExclusionTruth

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Balance

open Ordinal Order High Coding Visit Eval Schedule

universe u

variable {Γ : Type (u + 1)} {σ : Scope Γ (Obj height.{u})}
  {A X Y Z K I : Γ → Obj height}
  {a b r k x y z i t u v N T Q H : Obj height.{u}} {n m j : Coding.Stage.{u}}

def Live (r : Obj height.{u}) := ∃ k, Mem k r ∧ Visit.Probe r k

theorem live_bounded (x : Simple σ X) : Bounded Mem σ (fun w => Live (X w)) :=
  x.bex (bounded_probe x.lift Term.last.simple)

def BadGuess (_a x : Obj height.{u}) :=
  ∃ k P y, Visit.Probe (fst x) k ∧ Visit.names k P ∧ Visit.names (snd x) y ∧ (¬ Mem y P ∨ diagonal limit y)

theorem bad_native : Native2 Mem BadGuess.{u} := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have x := (@Term.coord (Obj height.{u}) 2 1).simple.lift.lift.lift
  let c := coords (α := Obj height.{u}) 2
  have k := (Term.last (v := c)).lift.lift
  have P := (Term.last (v := Bind c)).lift
  have y := Term.last (v := Bind (Bind c))
  exact ((SigmaOne.matrix (bounded_probe (simple_fst x) k.simple)).conj
    ((shown.native.apply k P).conj ((shown.native.on_simple (simple_snd x) y.simple).conj
      ((SigmaOne.matrix (Bounded.mem y P).neg).disj ((sectionAt_native limit).apply y y))))).ex.ex.ex

def Denied (_a x : Obj height.{u}) :=
  Program .test (fst x) (pair (fst (snd x)) (fst (snd (snd x)))) (snd (snd (snd (snd x))))

theorem denied_native : Native2 Mem Denied.{u} := by
  have x := (@Term.coord (Obj height.{u}) 2 1).simple
  exact native_program _ (simple_fst x) (simple_pair (simple_fst (simple_snd x))
    (simple_fst (simple_snd (simple_snd x))))
    (simple_snd (simple_snd (simple_snd (simple_snd x))))

def Offered (N T : Obj height.{u}) := Visit.Trace Denied false (zeroObj limit) (grid N) T

theorem offered_read (p : Offered N T) (c : Cut alpha N) (l : Mem b N)
    (w : Mem Q (alphabet N)) (v : Mem z N) :
    Mem (quintuple b (wholeRow b) Q Q z) T ↔ Output (Program .test b) (wholeRow b) Q z := by
  have h := alphabet_row c l
  have e : Mem (quintuple b (wholeRow b) Q Q z) (grid N) :=
    productObj_iff.mpr ⟨_,_,rfl,l,productObj_iff.mpr ⟨_,_,rfl,h,productObj_iff.mpr
      ⟨_,_,rfl,w,productObj_iff.mpr ⟨_,_,rfl,w,v⟩⟩⟩⟩
  rw [p.2,and_iff_right e]
  simp only [Denied,quintuple,fst_pair,snd_pair]
  rfl

def Rejected (N T : Obj height.{u}) :=
  Visit.Trace BadGuess false (zeroObj limit) (productObj N N) T

theorem square_small (c : Cut alpha N) : (productObj N N).val ∈ S alpha := by
  obtain ⟨_,h,rfl⟩ := (cut_iff limit proper.le _).mp c
  exact (S_rudClosed _).prod ((toZFSet_mem_S alpha_limit).mpr h) ((toZFSet_mem_S alpha_limit).mpr h)

theorem rejected_read (p : Rejected N T) (l : Mem r N) (v : Mem z N) :
    RowAt T r z ↔ ¬ BadGuess (zeroObj limit) (pair r z) := by
  have e : Mem (pair r z) (productObj N N) := productObj_iff.mpr ⟨_,_,rfl,l,v⟩
  rw [RowAt,p.2,and_iff_right e]
  rfl

theorem guess_iff {P : Obj height.{u}} (c : Mem r rows)
    (p : Visit.Probe r k) (m : Visit.names k P) :
    positive (diagonal limit) P ↔ ∀ z, Mem z rows → BadGuess (zeroObj limit) (pair r z) := by
  constructor
  · intro h z l
    obtain ⟨y,e,_⟩ := shown.total _ (row_cut l)
    simp only [BadGuess,fst_pair,snd_pair]
    exact ⟨k,P,y,p,m,e,imp_iff_not_or.mp (h y)⟩
  · intro h x l
    obtain ⟨i,q⟩ := shown.list.onto x
    have d := shown.list.domain _ _ q
    rw [projectum_eq] at d
    have a := h i d
    simp only [BadGuess,fst_pair,snd_pair] at a
    obtain ⟨j,W,y,b,u,v,f⟩ := a
    obtain rfl := Visit.Probe.single c p b
    obtain rfl := shown.list.single _ _ _ m u
    obtain rfl := shown.list.single _ _ _ q v
    exact f.resolve_left (not_not.mpr l)

end OrdinalRecursion.Splitting.Friedman.Balance
