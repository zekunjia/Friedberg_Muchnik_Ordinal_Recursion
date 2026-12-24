module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityRun
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PrioritySchedule

@[expose] public section

namespace OrdinalRecursion.Splitting.LowPriority

open Ordinal Order High Decision Single Addresses Eval Schedule Approximation Splitting.Priority

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  {n G H z p Y U w y i j W t X r k u C : Obj β}

theorem Request.top {a : Obj β} (e : Request h a n H i j W u C) : fst C = u := by
  obtain ⟨_,_,rfl⟩ := e
  exact fst_pair _ _

theorem Cancel.top {a : Obj β} (e : Cancel h l a n H k i u C) : fst C = u := by
  obtain ⟨_,_,_,_,v⟩ := e
  exact v.top

namespace Setup

variable (d : Setup h l) {a b c k' : StrictCofinalityIndex β} {x : Obj β}

def Fires (k a : StrictCofinalityIndex β) := Active h (d.row a) ∧ key (d.row a) = obj h k

def Selection (a : StrictCofinalityIndex β) (p Y U : Obj β) :=
  ∃ i b t X, Bit h i ∧ i ≠ fst p ∧ d.E b U ∧ d.L d.z (fst p) t X ∧
    ¬ d.D.big (meet (meet (tail h l (obj h a)) U) X) ∧
    Cancel h l d.a (obj h a) (d.H a) (fst (fst Y)) i (event p Y (pair b t)) (d.C a)

theorem cases_active (y : Active h (d.row a)) :
    Cut (tau β) (key (d.row a)) ∧
    ∃ b, d.B.F (key (d.row a)) (obj h a) b ∧
      ((Marker h (d.row a) (key (d.row a)) ∧ snd (fst (data (d.row a))) = b ∧
        ¬ Current h (d.H a) (key (d.row a)) b) ∨
       (Current h (d.H a) (key (d.row a)) b ∧ ∃ p U w v,
        Permit h d.B b (fst (data (d.row a))) p v ∧
        Ready h l d.E (d.G a) (d.H a) p (fst (data (d.row a))) U w ∧
        d.Selection a p (fst (data (d.row a))) U)) := by
  obtain ⟨z, _, g⟩ := d.at_step a
  have ne : fst (d.C a) ≠ (ops h).empty := by rw [←d.data_eq a]; exact y
  obtain ⟨c, b, u, e⟩ := g.resolve_left fun v => ne (v.2 ▸ fst_pair _ _)
  rcases e with ⟨m, t⟩|⟨m, v⟩
  · have eq := (d.data_eq a).trans t.top
    have f : key (d.row a) = fst (fst (fst z)) := by simp only [key,loc,eq,reset,fst_pair]
    rw [f]
    exact ⟨c,b,u,.inl ⟨⟨y,by rw [eq,reset,snd_pair],f⟩,
      by rw [eq,reset,fst_pair,snd_pair],m⟩⟩
  · obtain ⟨p,r,g⟩ := v.resolve_right fun j => ne (j.2 ▸ fst_pair _ _)
    obtain ⟨i,j,t,X,w,n,q,l',s,v⟩ := g.resolve_right fun j => ne j.2.top
    have f : fst (data (d.row a)) = fst z := by rw [d.data_eq,v.top,event,fst_pair]
    unfold key loc
    rw [f]
    exact ⟨c,b,u,.inr ⟨m,_,_,_,_,p,r,i,j,t,X,w,n,q,l',s,v⟩⟩

theorem priority (y : Active h (d.row a)) : ∃ k, d.Fires k a := by
  obtain ⟨k, r⟩ := of_cut h (show Cut (kappa β) (key (d.row a)) from
    toZFSet_subset_toZFSet_iff.mpr (Approximation.bound h) (d.cases_active y).1)
  exact ⟨k,y,r⟩

theorem action (y : RealAction h (d.row a)) :
    ∃ p U w, d.B.J (snd (loc (d.row a))) p ∧
      Ready h l d.E (d.G a) (d.H a) p (fst (data (d.row a))) U w ∧
      d.Selection a p (fst (data (d.row a))) U := by
  obtain ⟨_,_,_,v⟩ := d.cases_active y.1
  obtain ⟨_,p,U,w,r,m,t⟩ := v.resolve_left fun q => y.2 q.1.2.1
  exact ⟨p,U,w,(d.B.test _ _).mpr ⟨r,m.2.2⟩,t⟩

open Splitting.Priority.Run (request)

theorem at_request {Y p v U w : Obj β} (e : d.J (obj h a) (request Y p v U w))
    (c : Cut (tau β) (fst (fst Y))) (f : d.B.F (fst (fst Y)) (obj h a) y) :
    Act h l d.D d.B d.E d.L d.a d.z (obj h a) (d.G a) (d.H a) y Y p v U w (d.C a) := by
  obtain ⟨z,t,g⟩ := d.at_step a
  obtain rfl := d.list.lists.single _ _ _ t e
  simp only [request, fst_pair, snd_pair] at g
  obtain ⟨_,x,r,a'⟩ := g.resolve_left fun u => u.1 c
  exact (d.B.total _ _ c (obj_cut h a)).unique r f ▸ a'

theorem same_epoch {V : Obj β} (m : a ≤ b) (v : Epoch h (d.H a) (obj h k') V)
    (none : ¬ ∃ j < k', ∃ u, a ≤ u ∧ u < b ∧ d.Fires j u) :
    Epoch h (d.H b) (obj h k') V := by
  refine ⟨v.1, ?_, ?_⟩
  · intro z p y c
    obtain ⟨t,n,rfl⟩ := d.read p
    obtain ⟨j,f⟩ := d.priority y
    have r : t < a := lt_of_not_ge fun q => none ⟨j,(obj_mem h _ _).mp (f.2 ▸ c),t,q,n,f⟩
    exact v.2.1 _ (d.present r) y c
  · intro t u q
    apply v.2.2 t u
    intro z p
    obtain ⟨r,n,rfl⟩ := d.read p
    exact q _ (d.present (n.trans_le m))

def Occurs (h : IsSuccLimit β) (H k n : Obj β) :=
  ∃ z, Mem z H ∧ Active h z ∧ key z = k ∧ fst z = n

theorem events : Events.Record h d.Fires d.R (Occurs h) := by
  refine ⟨d.strict, fun n => ⟨_, d.valid n⟩, ?_, ?_⟩
  · have c := @Term.coord (Obj β) 3
    have z := (Term.last (v := coords (α := Obj β) 3)).simple
    exact (c 0).simple.bex ((bounded_active h z).conj
      (((simple_key z).eq (c 1).lift.simple).conj ((simple_fst z).eq (c 2).lift.simple)))
  · intro n G g j t m
    obtain rfl := d.at_time n g
    constructor
    · rintro ⟨z, v, a, y, r⟩
      obtain ⟨s, _, rfl⟩ := d.read v
      rw [time, obj_eq] at r
      exact r ▸ And.intro a y
    · exact fun v => ⟨_, d.present m, v.1, v.2, d.time t⟩

theorem current_unique (m : Current h (d.H a) k x) (v : Current h (d.H a) k y) : x = y := by
  obtain ⟨t, f, u, r, q⟩ := m
  obtain ⟨s, g, p, e, w⟩ := v
  obtain ⟨i, _, rfl⟩ := d.read f
  obtain ⟨j, _, rfl⟩ := d.read g
  have y := q _ g p
  have z := w _ f u
  rw [time, time, obj_mem] at y z
  obtain rfl := le_antisymm (le_of_not_gt z) (le_of_not_gt y)
  exact r.symm.trans e

theorem current_later (m : Current h (d.H a) k y) (l : a ≤ b)
    (no : ∀ t, a ≤ t → t < b → ¬ Marker h (d.row t) k) :
    Current h (d.H b) k y := by
  obtain ⟨z, v, r, p, t⟩ := m
  obtain ⟨s, w, rfl⟩ := d.read v
  refine ⟨_, d.present (w.trans_le l), r, p, fun x hx q => ?_⟩
  obtain ⟨j, u, rfl⟩ := d.read hx
  exact t _ (d.present (lt_of_not_ge fun e => no j e u q)) q

theorem after_reset (m : Marker h (d.row a) k) (r : snd (fst (data (d.row a))) = y) :
    Current h (d.H (next h a)) k y := by
  refine ⟨_, d.present (next_gt h _), m, r, fun z u _ => ?_⟩
  obtain ⟨t, n, rfl⟩ := d.read u
  rw [time, time, obj_mem]
  exact ((below_next h _ _).mp n).not_gt

theorem sample {Y p v U w : Obj β} (e : d.J (obj h a) (request Y p v U w))
    (c : Cut (tau β) (fst (fst Y))) (f : d.B.F (fst (fst Y)) (obj h a) y) :
    Current h (d.H (next h a)) (fst (fst Y)) y := by
  rcases d.at_request e c f with ⟨_, r⟩|⟨m, u⟩
  · have r := (d.data_eq a).trans r.top
    apply d.after_reset
    · refine ⟨?_, ?_, ?_⟩
      · rw [Active, r]; exact pair_not_empty h _ _
      · rw [r, reset, snd_pair]
      · rw [key, loc, r, reset, fst_pair, fst_pair, fst_pair]
    · rw [r, reset, fst_pair, snd_pair]
  · apply d.current_later m (next_gt h a).le
    intro t l z g
    obtain rfl := le_antisymm l ((below_next h _ _).mp z)
    rcases u with ⟨_,_,s⟩|⟨_,s⟩
    · rcases s with ⟨_,_,_,_,_,_,_,_,_,v⟩|⟨_,v⟩
      · have a := g.2.1
        rw [d.data_eq,v.top,event,snd_pair] at a
        exact pair_not_empty h _ _ a
      exact g.1 ((d.data_eq _).trans v.top)
    exact g.1 ((d.data_eq _).trans (s ▸ fst_pair _ _))

theorem marker_changes (m : Marker h (d.row a) k) (f : d.B.F k (obj h a) y) :
    ¬ Current h (d.H a) k y := by
  obtain ⟨c, b, u, r⟩ := d.cases_active m.1
  rw [m.2.2] at c u r
  obtain rfl := (d.B.total _ _ c (obj_cut h a)).unique u f
  rcases r with z|⟨_, _, _, _, _, _, _, z⟩
  · exact z.2.2
  · have t := m.2.1
    obtain ⟨_,_,_,_,_,_,_,_,_,v⟩ := z
    rw [d.data_eq,v.top, event, snd_pair] at t
    exact (pair_not_empty h _ _ t).elim

theorem current_stable (c : Cut (tau β) k) (f : ∀ t ≥ b, d.B.F k (obj h t) y) :
    ∃ a, b ≤ a ∧ ∀ t ≥ a, Current h (d.H t) k y := by
  let o := (ops h).empty
  let Y := pair (pair k o) o
  obtain ⟨n, e, w⟩ := d.list.often (request Y o o o o) _ (obj_cut h b)
  obtain ⟨s, rfl⟩ := of_cut h (d.list.lists.domain _ _ e)
  have m := (obj_mem h _ _).mp w
  have q : fst (fst Y) = k := by rw [show Y = _ from (rfl : Y = pair (pair k o) o), fst_pair, fst_pair]
  have g := d.sample e (q.symm ▸ c) (q.symm ▸ f s m.le)
  rw [q] at g
  have v := (m.trans (next_gt h s)).le
  refine ⟨_, v, fun t => ?_⟩
  have wf : WellFounded ((· < ·) : StrictCofinalityIndex β → _ → Prop) := wellFounded_lt
  induction t using wf.induction with
  | h t ih =>
    intro z
    exact d.current_later g z fun j l w y =>
      d.marker_changes y (f j (v.trans l)) (ih j w l)

end Setup
end OrdinalRecursion.Splitting.LowPriority
