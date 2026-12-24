module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongSteps

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal High Eval Schedule LowPriority

universe u

open Chart Decision
namespace Run

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  (d : Run h l) {n m t : StrictCofinalityIndex β}
  {a b c r Q U V W X Y Z P e j i k q w : Obj β}

theorem triple_in (p : d.Active n b) (v : Mem q (size (d.f n))) :
    Mem (triple (d.C.left b) (d.C.right b) q) (Long.Box 2 (size (d.f n))) :=
  Long.pair_prod.mpr ⟨p.2.1,Long.pair_prod.mpr ⟨p.2.2,v⟩⟩

theorem voted (p : d.Active n b) (u : t < n) :
    d.C.Voted (d.f n) (obj h t) b ↔ d.Vote t b := by
  rw [Voted,(d.tests n).1.2, and_iff_right (d.triple_in p (d.tick n (obj_cut h t)))]
  simp only [Cast,Chart.label,third,triple,fst_pair,snd_pair,d.C.recover b p.1]
  constructor
  · rintro ⟨Y,w,v⟩
    obtain rfl := d.single ((d.prior_of_pass (d.step n).pass).mp w).2 (d.installed t)
    rwa [saved_entry,index_entry] at v
  exact fun v => ⟨_,d.prior u,by rw [saved_entry,index_entry]; exact v⟩

theorem error (p : d.Active n b) :
    d.C.Error (d.f n) b ↔ ∃ P q y, d.Reads n (d.C.L.key b) P ∧ d.Reads n q y ∧
      Mem y P ∧ ¬ diagonal h y := by
  have test (q) (m : Mem q (size (d.f n))) :
      Mem (triple (d.C.left b) (d.C.right b) q) (check (d.f n)) ↔
      ∃ P y, d.Reads n (d.C.L.key b) P ∧ d.Reads n q y ∧ (¬Mem y P ∨ diagonal h y) := by
    rw [(d.tests n).2.2.1.2,and_iff_right (d.triple_in p m)]
    simp only [Clear,Chart.label,third,triple,fst_pair,snd_pair,d.C.recover b p.1,Reads]
  constructor
  · rintro ⟨k,q,m,v,r⟩
    obtain ⟨P,w⟩ := d.lookup k
    obtain ⟨y,t⟩ := d.lookup v
    exact ⟨P,q,y,w,t,not_not.mp (fun f => r ((test q m).mpr ⟨P,y,w,t,.inl f⟩)),
      fun f => r ((test q m).mpr ⟨P,y,w,t,.inr f⟩)⟩
  rintro ⟨P,q,y,w,t,m,p⟩
  refine ⟨d.shows w,q,d.input t,d.shows t,?_⟩
  intro r
  obtain ⟨X,Y,f,g,s⟩ := (test q (d.input t)).mp r
  obtain rfl := d.C.D.unique l f w
  obtain rfl := d.C.D.unique l g t
  exact p (s.resolve_left (not_not.mpr m))

end Run

end OrdinalRecursion.Splitting.LowLong
