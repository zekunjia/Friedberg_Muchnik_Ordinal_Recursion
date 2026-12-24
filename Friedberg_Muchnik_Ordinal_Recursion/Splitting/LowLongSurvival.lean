module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongTransmission
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongForecast
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongPayments
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongEligibility

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal High Eval Schedule LowPriority

universe u

open Chart Decision
namespace Run

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  (d : Run h l) {n m t : StrictCofinalityIndex β}
  {a b c r Q U V W X Y Z P e j i k q w : Obj β}

theorem knows (k : d.Correct b) : d.Knows b :=
  fun a t p => (k a _ p (obj_cut h t)).1.trans d.v_iff

theorem foresees (k : d.Correct b) (v : d.C.L.Before a b)
    (ct : Cut (kappa β) j) (ci : Cut (kappa β) i) :
    d.C.L.Harm b a (stamp h l (obj h m) j i) ↔
      d.Action m a ∧ j = d.r m ∧ i = d.C.side a (obj h m) :=
  (k a _ v (stamp_short h l (obj_cut h m) ct ci)).2.trans (d.r_iff ct ci)

theorem resists (k : d.Correct b) (v : d.Keep n b q) (r : d.Reads n q Y) (nm : n ≤ m)
    (p : d.Action m a) (i : turn h l (obj h n) = d.C.side a (obj h m)) :
    ¬ d.F.Big d.z (turn h l (obj h n)) (d.r m) (meet (d.C.area (d.f m) a) (fst Y)) := by
  by_cases ab : d.C.L.Before a b
  · have u := (d.foresees (m := m) k ab (d.index_short m) (turn_tick h l _)).mpr ⟨p,rfl,i⟩
    have t : d.C.Safe (d.f n) b q := v.1.2.2.2.2.2.2.2
    rw [Safe,d.time] at t
    have g := t _ ab.1 ab.2 _ (obj_cut h m) (mt (obj_mem h _ _).mp nm.not_gt)
      _ (d.index_short m) u
    have z := (d.tiny v.1.1 (d.active_before v.1.1 ab.1) r (obj_cut h m) (d.index_short m)).mp g
    rwa [d.forecast (d.knows k) v.1.1.1 ab p n] at z
  have s : d.Vote n b := ⟨q,d.input r,v⟩
  have f := d.follows (d.knows k) s p nm i ab
  exact fun x => (d.own v.1 r).mp v
    (d.F.mono _ _ _ _ _ _ (d.index_short n) (d.index_short m) (d.index_mono nm)
      (fun y z => mem_meet.mpr ⟨f y (mem_meet.mp z).1,(mem_meet.mp z).2⟩) x)

theorem succeeds (k : d.Correct b) (v : d.Keep n b q) (e' : d.C.D.entry (d.C.L.key b) e) :
    ∃ U w, ¬SectionOfCode h e (triple (tagSupport b (source h l)) U w) ∧
      positive (d.A (turn h l (obj h n))) U := by
  obtain ⟨j,u⟩ := d.lookup v.1.2.2.1
  obtain rfl := d.C.D.listing.single _ _ _ (d.sound u) e'
  obtain ⟨Y,r⟩ := d.lookup v.1.2.2.2.2.1
  have c := (d.clean v.1.1 u r).mp v.1.2.2.2.2.2.1
  refine ⟨fst Y,snd Y,fun s => c (.inr (.inl s)),?_⟩
  intro w x
  have b₁ : Cut (projectum β) w :=
    (not_not.mp (fun y => c (.inl y))) w x
  have out : ¬d.F.O d.z (d.step n).G (turn h l (obj h n)) w :=
    fun y => c (.inr (.inr ⟨w,x,y⟩))
  by_contra no
  rcases (d.solution.account _ _ b₁).mp no with j|⟨t,X,a,r'⟩
  · exact out ((d.solution.earlier _ _ _ _ (obj_cut h n) (d.step n).pass).mpr (.inl j))
  obtain ⟨m,rfl,rfl⟩ := d.read a
  have nm := le_of_not_gt (fun p => out (d.old r' p))
  obtain ⟨a,v',s,g⟩ := d.escape r' (d.protect v nm) (d.persists nm r) x
  exact d.resists k v r nm v' s g

end Run

end OrdinalRecursion.Splitting.LowLong
