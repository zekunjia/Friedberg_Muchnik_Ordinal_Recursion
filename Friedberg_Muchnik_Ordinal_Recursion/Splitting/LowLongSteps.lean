module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongRun

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal High Eval Schedule LowPriority

universe u

open Chart Decision
namespace Run

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  (d : Run h l) {n m t : StrictCofinalityIndex β}
  {a b c r Q U V W X Y Z P e j i k q w : Obj β}

theorem installed (n : StrictCofinalityIndex β) : d.record (obj h n) (d.entry n) :=
  (d.step n).record

theorem read (p : d.record i X) : ∃ n, i = obj h n ∧ X = d.entry n := by
  obtain ⟨n,rfl⟩ := of_cut h (show Cut (kappa β) i from p.choose_spec.1.1)
  exact ⟨n,rfl,d.single p (d.installed n)⟩

theorem prior (u : n < m) : Single.Prior d.E (d.step m).G (obj h n) (d.entry n) :=
  (d.prior_of_pass (d.step m).pass).mpr ⟨(obj_mem h _ _).mpr u,d.installed n⟩

theorem index_mono (u : n ≤ m) : Mem (d.r n) (d.r m) ∨ d.r n = d.r m := by
  rcases u.eq_or_lt with rfl|u
  · exact .inr rfl
  have p := d.prior u
  refine d.solution.increasing _ _ _ _ _ _ _ _ (d.step m).installed
    _ _ _ _ _ _ _ p ?_
  obtain ⟨k,t,r⟩ := p
  obtain ⟨X,c,v⟩ := (d.step m).pass.2 _ _ t
  rw [d.names.list.single _ _ _ c r] at v
  exact v

theorem index_short (n : StrictCofinalityIndex β) : Cut (kappa β) (d.r n) := (d.step n).short

@[simp] theorem saved_entry (n : StrictCofinalityIndex β) : saved (d.entry n) = d.f n := by
  simp only [saved,entry,Batch.record,quintuple,fst_pair,f]

@[simp] theorem index_entry (n : StrictCofinalityIndex β) : Chart.index (d.entry n) = d.r n := by
  simp only [Chart.index,entry,Batch.record,quintuple,fst_pair,snd_pair,r]

@[simp] theorem time (n : StrictCofinalityIndex β) : now (d.f n) = obj h n :=
  (d.C.inspect (d.step n).test).1

@[simp] theorem bound (n : StrictCofinalityIndex β) : size (d.f n) = d.C.D.bound l n :=
  (d.C.inspect (d.step n).test).2.1

@[simp] theorem table (n : StrictCofinalityIndex β) : shown (d.f n) = d.C.D.table n :=
  (d.C.inspect (d.step n).test).2.2.1

theorem tests (n : StrictCofinalityIndex β) : d.C.Tables d.F d.E d.z (d.step n).G (d.f n) :=
  (d.C.inspect (d.step n).test).2.2.2.1

theorem starts (n : StrictCofinalityIndex β) : (d.step n).B = launch h l (d.f n) :=
  (d.C.inspect (d.step n).test).2.2.2.2

theorem width (n : StrictCofinalityIndex β) : Cut (Batch.width β) (size (d.f n)) := by
  rw [d.bound]
  exact d.C.D.width l n

theorem tick (n : StrictCofinalityIndex β) (p : Cut (kappa β) q) : Mem q (size (d.f n)) := by
  rw [d.bound]
  exact d.C.D.tick l n p

theorem bits (n : StrictCofinalityIndex β) (i : Bool) : Mem (boolObj h i) (size (d.f n)) :=
  d.tick n (bit_short h i)

def Reads (n : StrictCofinalityIndex β) (q U : Obj β) := d.C.D.Read l (shown (d.f n)) q U
def Active (n : StrictCofinalityIndex β) (b : Obj β) := d.C.Active (size (d.f n)) b
def Vote (n : StrictCofinalityIndex β) (b : Obj β) := d.C.Vote (d.f n) (d.r n) b
def Action (n : StrictCofinalityIndex β) (b : Obj β) := d.C.Action (d.f n) (d.r n) b
def Want (n : StrictCofinalityIndex β) (b q : Obj β) := d.C.Match (d.f n) b q
def Keep (n : StrictCofinalityIndex β) (b q : Obj β) := d.C.Keep (d.f n) (d.r n) b q

theorem active_before (u : d.Active n b) (t : Mem a (d.C.L.pred b)) : d.Active n a := by
  simp only [Active,d.bound] at u ⊢
  exact d.C.active_before u t

theorem active_mono (p : n ≤ m) (u : d.Active n b) : d.Active m b := by
  simp only [Active,d.bound] at u ⊢
  exact d.C.active_mono u p

theorem active (p : d.C.L.Valid b) : ∃ n, ∀ m ≥ n, d.Active m b := by
  simp only [Active,d.bound]
  exact d.C.eventually_active p

theorem input (v : d.Reads n q U) : Mem q (size (d.f n)) := by
  rw [d.bound]
  apply d.C.D.input l (W := U)
  rwa [Reads,d.table] at v

theorem shows (v : d.Reads n q U) : d.C.Seen (d.f n) q := by
  refine ⟨_, ?_, v.1⟩
  rw [Reads,d.table] at v
  rw [d.table]
  exact d.C.D.cert.domain _ _ ((d.C.D.row _ _ _).mp v.1).2.2

theorem lookup (r : d.C.Seen (d.f n) q) : ∃ Y, d.Reads n q Y := by
  unfold Seen at r
  rw [d.table] at r
  obtain ⟨k,_,u⟩ := r
  obtain ⟨Y,t,_⟩ := d.C.D.named _ _ _ u
  exact ⟨Y,by rw [Reads,d.table]; exact (d.C.D.row_iff l n).mpr ⟨_,u,t⟩⟩

theorem sound (v : d.Reads n q U) : d.C.D.entry q U := by
  rw [Reads,d.table] at v
  exact d.C.D.sound l v

theorem persists (p : n ≤ m) (v : d.Reads n q U) : d.Reads m q U := by
  simp only [Reads,d.table] at v ⊢
  exact d.C.D.persists l p v

theorem visible (v : d.C.D.entry q U) : ∃ n, ∀ m ≥ n, d.Reads m q U := by
  simp only [Reads,d.table]
  exact d.C.D.shown l v

end Run

end OrdinalRecursion.Splitting.LowLong
