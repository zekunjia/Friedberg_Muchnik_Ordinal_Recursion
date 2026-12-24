module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowLongSurvival
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Joint

@[expose] public section

namespace OrdinalRecursion.Splitting.LowLong

open Order Ordinal High Eval Schedule LowPriority

universe u

open Chart Decision
namespace Run

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  (d : Run h l) {n m t : StrictCofinalityIndex β}
  {a b c r Q U V W X Y Z P e j i k q w : Obj β}

theorem safe (u : d.Active n b) (k : d.Correct b) (r : d.Reads n q Y)
    (p : positive (d.A (turn h l (obj h n))) (fst Y)) : d.C.Safe (d.f n) b q := by
  rw [Safe,d.time]
  intro a o t m cm e j cj g
  obtain ⟨m,rfl⟩ := of_cut h cm
  have le : n ≤ m := le_of_not_gt (mt (obj_mem h _ _).mpr e)
  have ab : d.C.L.Before a b := ⟨o,t⟩
  obtain ⟨v,rfl,hg⟩ := (d.foresees k ab cj (turn_tick h l _)).mp g
  rw [d.tiny u (d.active_before u o) r cm cj,d.forecast (d.knows k) u.1 ab v n,hg]
  rw [hg] at p
  exact d.small v (d.persists le r) p

theorem acts (u : d.Want n b q) (k : d.Correct b) (v : ∀ m, ¬ d.Vote m b) : d.Action n b := by
  refine .inl ⟨⟨q,u.2.2.2.1,u⟩,v n,?_,?_⟩
  · rw [d.time]
    intro t m
    obtain ⟨j,rfl⟩ := of_cut h ((obj_cut h n).of_mem m)
    exact mt (d.voted u.1 ((obj_mem h _ _).mp m)).mp (v j)
  intro a e f x
  rw [d.time]
  exact (d.knows k a n ⟨e,f⟩).mpr x

theorem finishes (u : d.Want n b q) (k : d.Correct b) (r : d.Reads n q Y)
    (p : positive (d.A (turn h l (obj h n))) (fst Y)) : ∃ m, d.Vote m b := by
  by_contra! no
  have y := d.acts u k no
  have s : d.C.side b (obj h n) = turn h l (obj h n) := by
    simp only [Chart.side,Long.branch,d.not_code u,↓reduceIte]
  have g := d.small y r (by rw [s];exact p)
  rw [s] at g
  exact no n ⟨q,d.input r,(d.own u r).mpr g⟩

theorem chosen {s : Bool} (v : d.C.L.Side s b) :
    d.C.ChosenSide i b ↔ i = boolObj h s := by
  cases s
  · exact ⟨fun p => (p.resolve_right fun m => (d.C.L.exclusive _ _ v).2 m.2).1,
      fun p => .inl ⟨p,v⟩⟩
  · exact ⟨fun p => (p.resolve_left fun m => (d.C.L.exclusive _ _ v).2 m.2).1,
      fun p => .inr ⟨p,v⟩⟩

theorem finish (s : Bool) (p : d.C.L.Valid b) (v : d.C.L.Side s b)
    (e' : d.C.D.entry (d.C.L.key b) e) (k : d.Correct b)
    (y : ¬SectionOfCode h e (triple (tagSupport b (source h l)) U w))
    (g : positive (d.A (boolObj h s)) U) : ∃ n, d.Vote n b := by
  obtain ⟨q,r⟩ := d.C.D.listing.onto (pair U w)
  obtain ⟨j,a⟩ := d.active p
  obtain ⟨m,u⟩ := d.visible e'
  obtain ⟨t,z⟩ := d.visible r
  obtain ⟨n,bnd,hg,side⟩ := d.C.L.cofinal _ p s (max (max j m) t)
  have o := a n (((le_max_left j m).trans (le_max_left _ _)).trans bnd)
  have r := u n (((le_max_right j m).trans (le_max_left _ _)).trans bnd)
  have q' := z n ((le_max_right _ _).trans bnd)
  have good : positive (d.A (turn h l (obj h n))) (fst (pair U w)) := by
    rwa [side,fst_pair]
  apply d.finishes _ k q' good
  refine ⟨o,(d.chosen v).mpr (by rwa [d.time]),d.shows r,d.input q',d.shows q',
    (d.clean o r q').mpr ?_,by rw [d.time];exact hg,d.safe o k q' good⟩
  rw [Invalid,side,fst_pair,snd_pair]
  rintro (no|no|⟨x,tx,no⟩)
  · exact no fun x h => d.solution.below _ _ (g _ h)
  · exact y no
  · exact d.former no (d.solution.below _ _ (g _ tx)) (g _ tx)

def Done (b : Obj β) := ∃ t, d.V b t

theorem done_strict : StrictPredicate Mem d.Done :=
  (d.v_strict.apply (Term.coord 0).lift .last).ex

theorem done : d.Done b ↔ ∃ n, d.Vote n b := by
  constructor
  · rintro ⟨t,X,r,g⟩
    obtain ⟨n,rfl,rfl⟩ := d.read r
    rw [saved_entry,index_entry] at g
    exact ⟨n,g⟩
  rintro ⟨n,v⟩
  exact ⟨_,d.v_iff.mpr v⟩

theorem answers (s : Bool) :
    OppositeAnswers h (source h l) d.Done (d.A (boolObj h s)) := by
  intro e
  obtain ⟨b,p,v,m,k⟩ := d.correct s e
  refine ⟨b,d.done.trans ⟨?_,?_⟩⟩
  · rintro ⟨n,q,_,t⟩
    have u := d.succeeds k t m
    have y := (d.chosen v).mp t.1.2.1
    rw [d.time] at y
    rwa [y] at u
  rintro ⟨U,w,y,g⟩
  exact d.finish s p v m k y g

end Run

end OrdinalRecursion.Splitting.LowLong
