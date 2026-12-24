module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongFacts

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal High Eval Schedule LowPriority

universe u

open Chart Decision
namespace Run

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  (d : Run h l) {n m t : StrictCofinalityIndex β}
  {a b c r Q U V W X Y Z P e j i k q w : Obj β}

theorem clean (p : d.Active n b) (e₁ : d.Reads n (d.C.L.key b) e) (t : d.Reads n q Y) :
    d.C.Clean (d.f n) b q ↔
      ¬ Invalid d.F l d.z (d.step n).G (turn h l (obj h n)) b e Y := by
  rw [Clean,(d.tests n).2.2.2.1.2,and_iff_right (d.triple_in p (d.input t))]
  simp only [Failed,Chart.label,third,triple,fst_pair,snd_pair,d.C.recover b p.1,d.time]
  refine not_congr ⟨?_,fun c => ⟨_,_,e₁,t,c⟩⟩
  rintro ⟨j,X,g,u,v⟩
  obtain rfl := d.C.D.unique l g e₁
  obtain rfl := d.C.D.unique l u t
  exact v

theorem tiny (p : d.Active n b) (s : d.Active n a) (t : d.Reads n q Y)
    (ct : Cut (kappa β) i) (cr : Cut (kappa β) r) :
    d.C.SmallAt (d.f n) q b a i r ↔ ¬d.F.Big d.z (turn h l (obj h n)) r
      (meet (d.C.region (votes (d.f n)) b a i) (fst Y)) := by
  have m : Mem (pair (d.C.left b) (pair (d.C.right b)
      (quintuple (d.C.left a) (d.C.right a) q i r))) (Long.Box 6 (size (d.f n))) :=
    Long.pair_prod.mpr ⟨p.2.1,Long.pair_prod.mpr ⟨p.2.2, Long.pair_prod.mpr
      ⟨s.2.1,Long.pair_prod.mpr ⟨s.2.2, Long.pair_prod.mpr
      ⟨d.input t,Long.pair_prod.mpr ⟨d.tick n ct,d.tick n cr⟩⟩⟩⟩⟩⟩
  rw [SmallAt,(d.tests n).2.2.2.2.2,and_iff_right m]
  simp only [Tiny,Chart.label,third,quintuple,fst_pair,snd_pair,d.C.recover b p.1,
    d.C.recover a s.1,d.time]
  refine ⟨?_,fun c => ⟨_,t,c⟩⟩
  rintro ⟨X,g,u⟩
  obtain rfl := d.C.D.unique l g t
  exact u

theorem own (p : d.Want n b q) (r : d.Reads n q Y) :
    d.Keep n b q ↔ ¬ d.F.Big d.z (turn h l (obj h n)) (d.r n)
      (meet (d.C.area (d.f n) b) (fst Y)) := by
  unfold Want at p
  rw [Keep,Chart.Keep,and_iff_right p,area,d.time]
  exact d.tiny p.1 p.1 r (obj_cut h n) (d.index_short n)

theorem protect (p : d.Keep n b q) (u : n ≤ m) :
    d.C.Protect (d.f m) (d.r m) (turn h l (obj h n)) q := by
  have a : d.Active n b := p.1.1
  rcases u.eq_or_lt with rfl|u
  · refine .inr ⟨by rw [d.time],_,a.2.1,_,a.2.2,?_⟩
    rw [d.C.recover b a.1]
    exact p
  apply Or.inl
  have y : Mem q (size (d.f m)) := by
    have v := p.1.2.2.2.1
    rw [d.bound] at v ⊢
    exact d.C.D.mono_bound l u.le v
  rw [(d.tests m).2.1.2]
  refine ⟨Long.pair_prod.mpr ⟨d.tick m (turn_tick h l _),y⟩,?_⟩
  exact ⟨_,_,b,d.prior u,by rw [fst_pair,saved_entry,d.time],
    by rw [saved_entry,index_entry,snd_pair]; exact p⟩

theorem former (p : d.F.O d.z (d.step n).G i w) (k : Cut (projectum β) w) : ¬ d.A i w := by
  apply (d.solution.account _ _ k).mpr
  rcases (d.solution.earlier _ _ _ _ (obj_cut h n) (d.step n).pass).mp p with e|⟨m,X,q,r⟩
  · exact .inl e
  exact .inr ⟨m,X,((d.prior_of_pass (d.step n).pass).mp q).2,r⟩

theorem old (e : Batch.Omitted d.rq d.J (d.entry n) i w) (p : n < m) :
    d.F.O d.z (d.step m).G i w :=
  (d.solution.earlier _ _ _ _ (obj_cut h m) (d.step m).pass).mpr
    (.inr ⟨_,_,d.prior p,e⟩)

end Run

end OrdinalRecursion.Splitting.LowLong
