module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongReports
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongFacts

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace LowLong

open High Eval Schedule

variable {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}

open Chart Decision LowPriority
namespace Run

variable (d : Run h l) {a b t i : Obj β} {n : StrictCofinalityIndex β}

theorem correct_code (e : Obj β) :
    ∃ b, d.C.L.Valid b ∧ d.C.L.Code b ∧ d.C.D.entry (d.C.L.key b) e ∧
      ∀ a n, Mem a (d.C.L.pred b) → Cut (kappa β) n → (d.C.L.Vote b a n ↔ d.V a n) := by
  obtain ⟨j,f⟩ := d.C.D.listing.onto e
  obtain ⟨b,q,r,c,t⟩ := d.complete.correct_code j (d.C.D.listing.domain _ _ f)
    d.V d.v_strict d.permitted
  exact ⟨b,q,r,by rw [c]; exact f,t⟩

theorem agreed_iff (p : d.Active n b) :
    d.C.Agreed (d.f n) b ↔
      ∀ a, Mem a (d.C.L.pred b) → ∀ t, Mem t (obj h n) → d.V a t → d.C.L.Vote b a t := by
  rw [Agreed,d.time]
  have exact_vote (a) (c : Mem a (d.C.L.pred b)) (t) (e : Mem t (obj h n)) :
      d.C.Voted (d.f n) t a ↔ d.V a t := by
    obtain ⟨s,rfl⟩ := of_cut h ((obj_cut h n).of_mem e)
    rw [d.voted (d.active_before p c) ((obj_mem h _ _).mp e),d.v_iff]
  exact ⟨fun f a c t e m => f a c t e ((exact_vote a c t e).mpr m),
    fun f a c t e m => f a c t e ((exact_vote a c t e).mp m)⟩

theorem err_iff (p : d.Active n b) :
    d.Err (d.C.L.key b) (obj h n) ↔ d.C.Error (d.f n) b := by
  constructor
  · rintro ⟨X,r,a,u,e,v⟩
    obtain rfl := d.single r (d.installed n)
    rw [saved_entry] at u v
    rw [d.error p, ← e]
    exact (d.error u).mp v
  intro k
  exact ⟨_,d.installed n,b,by rw [saved_entry]; exact p,rfl,by rw [saved_entry]; exact k⟩

theorem triggered (p : d.Active n b) (c : d.C.L.Code b) :
    d.Action n b ↔ Trigger d.C.L d.V d.Err b (obj h n) := by
  have no : ¬ d.C.Hit (d.f n) (d.r n) b := by
    rintro ⟨⟨_,_,_,s,_⟩,_⟩
    rcases s with ⟨_,v⟩|⟨_,v⟩ <;> exact (d.C.L.exclusive _ _ v).1 c
  have same : d.C.Agrees (d.f n) (d.r n) b ↔
      ∀ a, Mem a (d.C.L.pred b) → d.V a (obj h n) → d.C.L.Vote b a (obj h n) := by
    rw [Agrees,d.time]
    exact ⟨fun q a r k => q a r (d.C.L.code_before _ _ p.1 c r) (d.v_iff.mp k),
      fun q a r _ k => q a r (d.v_iff.mpr k)⟩
  rw [Action,Chart.Action,or_iff_right no,Chart.Cancel,and_iff_right (show d.C.Active _ b from p),
    and_iff_right c,d.agreed_iff p,same,Trigger,d.err_iff p]

theorem accurate : Accurate d.C.L d.V d.R d.Err d.I := by
  intro b w v c e _
  have active_at (n) : d.Active n b := by
    rw [Active,d.bound]
    exact d.extra _ v c e n
  have side_eq (t) : d.C.side b t = opposite h l t := by
    simp only [Chart.side,Long.branch,c,↓reduceIte,opposite]
  constructor
  · rintro ⟨t,X,r,u,q⟩
    obtain ⟨n,rfl,rfl⟩ := d.read r
    rw [saved_entry,index_entry] at u
    rw [index_entry,side_eq] at q
    exact ⟨_,obj_cut h n,_,d.index_short n,q,d.i_iff.mpr rfl,(d.triggered (active_at n) c).mp u⟩
  rintro ⟨t,p,m,_,rfl,i,s⟩
  obtain ⟨n,rfl⟩ := of_cut h p
  obtain rfl := d.i_iff.mp i
  exact ⟨_,_,d.installed n,by rw [saved_entry,index_entry]; exact (d.triggered (active_at n) c).mpr s,
    by rw [index_entry,side_eq]⟩

def Correct (b : Obj β) := ∀ a t, d.C.L.Before a b → Cut (kappa β) t →
  (d.C.L.Vote b a t ↔ d.V a t) ∧ (d.C.L.Harm b a t ↔ d.R a t)

theorem correct (s : Bool) (e : Obj β) :
    ∃ b, d.C.L.Valid b ∧ d.C.L.Side s b ∧ d.C.D.entry (d.C.L.key b) e ∧ d.Correct b := by
  obtain ⟨j,f⟩ := d.C.D.listing.onto e
  obtain ⟨b,q,r,c,t⟩ := d.complete.correct_diag s j (d.C.D.listing.domain _ _ f)
    d.V d.R d.Err d.I d.v_strict d.r_strict d.err_strict d.i_strict d.permitted d.accurate
  exact ⟨b,q,r,by rw [c]; exact f,t⟩

end Run
end LowLong
end OrdinalRecursion.Splitting
