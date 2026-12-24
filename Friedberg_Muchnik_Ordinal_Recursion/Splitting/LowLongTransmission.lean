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

theorem acting (e : d.Action n a) : d.Active n a := by
  rcases e with ⟨⟨_,_,p⟩,_⟩|p
  · exact p.1
  exact p.1

theorem own_turn (p : d.Want n a q) : d.C.L.Turn a (obj h n) := by
  rw [← d.time]
  exact p.2.2.2.2.2.2.1

theorem not_code (p : d.Want n a q) : ¬ d.C.L.Code a :=
  p.2.1.elim (fun y => (d.C.L.exclusive _ _ y.2).1) (fun y => (d.C.L.exclusive _ _ y.2).1)

theorem is_hit (e : d.Action n b) (p : turn h l (obj h n) = d.C.side b (obj h n)) :
    d.C.Hit (d.f n) (d.r n) b := by
  apply e.resolve_right
  intro g
  rw [Chart.side,Long.branch,ite_eq_left g.2.1,Long.branch] at p
  split at p
  · rename_i k
    exact zero_ne_one h (k.symm.trans p)
  · exact absurd p (by assumption)

theorem transmits (u : d.Action m b) (v : d.C.Inside (votes (d.f m)) b b (obj h m) r)
    (a' : Mem a (d.C.L.pred b)) (k : d.Vote n a)
    (p : n < m ∨ n = m ∧ turn h l (obj h n) = d.C.side b (obj h m) ∧ ¬Mem b (d.C.L.pred a)) :
    d.C.L.Vote r a (obj h n) := by
  rcases p with p|⟨rfl,q,hb⟩
  · have s := (d.voted (d.active_before (d.acting u) a') p).mpr k
    have i := (obj_mem h _ _).mpr p
    rcases v.2.2 with ⟨c,rfl⟩|⟨_,j⟩
    · have g : d.C.Cancel (d.f m) (d.r m) r := u.resolve_left (by
        rintro ⟨⟨q,_,x⟩,_⟩
        exact d.not_code x c)
      exact g.2.2.1 a a' _ (by rw [d.time]; exact i) s
    exact (j.2.2 a a').1 _ i (.inl ⟨rfl,s⟩)
  have g := d.is_hit u q
  have w := g.2.2.2 _ a' hb k
  rw [d.time] at w
  rcases v.2.2 with ⟨_,rfl⟩|⟨_,j⟩
  · exact w
  exact (j.2.2 a a').2 hb w

def Knows (b : Obj β) :=
  ∀ c t, d.C.L.Before c b → (d.C.L.Vote b c (obj h t) ↔ d.Vote t c)

theorem earlier (q : d.C.L.Valid b) (e : d.C.L.Before a b) (p : Mem c (d.C.L.pred a)) :
    d.C.L.Before c b :=
  ⟨d.C.L.trans _ _ _ q p e.1,
    fun r => e.2 (d.C.L.trans _ _ _ (d.C.L.earlier _ _ q e.1) r p)⟩

theorem forecast (k : d.Knows b) (q : d.C.L.Valid b) (p : d.C.L.Before a b)
    (u : d.Action m a) (n : StrictCofinalityIndex β) :
    d.C.region (votes (d.f n)) b a (obj h m) = d.C.area (d.f m) a := by
  have ne : b ≠ a := by
    rintro rfl
    exact p.2 p.1
  have v (c i) (w : Mem c (d.C.L.pred a)) (t : Mem i (obj h m)) :
      d.C.History (votes (d.f n)) b a i c ↔ d.C.History (votes (d.f m)) a a i c := by
    obtain ⟨j,rfl⟩ := of_cut h ((obj_cut h m).of_mem t)
    simp only [History,ne,false_and,false_or,ne_eq,not_false_eq_true,true_and,not_true_eq_false,or_false]
    exact (k c j (d.earlier q p w)).trans (d.voted (d.active_before (d.acting u) w)
      ((obj_mem h _ _).mp t)).symm
  apply obj_ext
  intro x
  rw [area,d.time,d.C.mem_region,d.C.mem_region]
  refine exists_congr fun r => and_congr ?_ Iff.rfl
  unfold Inside Admits
  refine and_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr Iff.rfl ?_)))))
  apply forall_congr'
  intro c
  apply forall_congr'
  intro hc
  refine and_congr ?_ Iff.rfl
  exact forall_congr' fun i => forall_congr' fun t =>
    imp_congr (v c i hc t) Iff.rfl

theorem different (v : d.Vote n b) (e : d.Action m b) (p : n ≤ m) : False := by
  obtain ⟨q,_,u,_⟩ := id v
  have t := e.resolve_right (fun c => d.not_code u c.2.1)
  rcases p.eq_or_lt with rfl|p
  · exact t.2.1 v
  have k := d.voted (d.acting e) p
  exact t.2.2.1 _ (by rw [d.time]; exact (obj_mem h _ _).mpr p) (k.mpr v)

theorem follows (k : d.Knows a) (v : d.Vote n a) (e : d.Action m b) (p : n ≤ m)
    (i : turn h l (obj h n) = d.C.side b (obj h m)) (ba : ¬ d.C.L.Before b a) :
    ∀ w, Mem w (d.C.area (d.f m) b) → Mem w (d.C.area (d.f n) a) := by
  have ne : a ≠ b := by
    rintro rfl
    exact d.different v e p
  have g := v
  obtain ⟨q,_,u,_⟩ := g
  have va := u.1.1
  have vb := (d.acting e).1
  have ab : Mem a (d.C.L.pred b) := by
    by_contra neg
    exact ba ⟨((d.C.L.compare _ _ va vb).resolve_left neg).resolve_left ne,neg⟩
  have eq (p : n = m) : ¬ Mem b (d.C.L.pred a) := by
    subst m
    obtain ⟨⟨j,_,w⟩,_⟩ := d.is_hit e i
    exact fun c => ne (d.C.L.turn_unique _ _ _ va vb (d.own_turn u) (d.own_turn w) ab c)
  intro w y
  rw [area,d.time,d.C.mem_region] at y ⊢
  obtain ⟨r,o,s⟩ := y
  have j := d.transmits e o ab v (p.lt_or_eq.imp_right fun t => ⟨t,i,eq t⟩)
  have a' : Mem a (d.C.L.pred r) := by
    rcases o.2.2 with ⟨_,rfl⟩|⟨_,r⟩
    · exact ab
    exact d.C.L.trans _ _ _ o.1 ab r.1
  refine ⟨r,⟨o.1,o.2.1,.inr ⟨d.not_code u,a',j,?_⟩⟩,s⟩
  intro c g
  have cb := d.C.L.trans _ _ _ vb g ab
  constructor
  · intro t b y
    obtain ⟨t,rfl⟩ := of_cut h ((obj_cut h n).of_mem b)
    have lt := (obj_mem h _ _).mp b
    have z := (d.voted (d.active_before u.1 g) lt).mp
      (y.resolve_right fun f => f.1 rfl).2
    exact d.transmits e o cb z (.inl (lt.trans_le p))
  intro t y
  have z := (k c n ⟨g,t⟩).mp y
  exact d.transmits e o cb z (p.lt_or_eq.imp_right fun a =>
    ⟨a,i,fun s => t (d.C.L.trans _ _ _ (d.C.L.earlier _ _ va g) ab s)⟩)

end Run

end OrdinalRecursion.Splitting.LowLong
