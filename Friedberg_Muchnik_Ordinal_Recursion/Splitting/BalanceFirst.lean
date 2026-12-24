module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.BalanceMatrices

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Balance

open Ordinal Order High Coding Visit Eval Schedule

universe u

variable {Γ : Type (u + 1)} {σ : Scope Γ (Obj height.{u})}
  {A X Y Z K I : Γ → Obj height}
  {a b r k x y z i t u v N T Q H : Obj height.{u}} {n m j : Coding.Stage.{u}}

variable {d : Sheet.{u}} {Z' : Γ → Sheet.{u}}

theorem row_cases (x : Mem r rows) (y : Mem b rows) : Mem r b ∨ r = b ∨ Mem b r := by
  obtain ⟨i,h,rfl⟩ := (cut_iff limit proper.le _).mp x
  obtain ⟨j,k,rfl⟩ := (cut_iff limit proper.le _).mp y
  rw [point_mem,point_eq,point_mem]
  exact lt_trichotomy i j

theorem earlier (y : Mem b rows) (z : Mem r b) : Mem r rows := (show Cut alpha b from y).of_mem z

theorem below_first (p : Mem b rows) (q : Mem a b) (r : Mem x a) : Mem x b :=
  ((ZFSet.isOrdinal_toZFSet alpha).mem p).isTransitive.mem_trans r q

theorem mismatch (p : Mem b rows) (q : ¬ d.correctTo r b) :
    ∃ a, Mem a b ∧ d.correctTo r a ∧ ¬d.same r a := by
  unfold Sheet.correctTo at q
  push Not at q
  let P := {i : Ordinal.{u} | ∃ h : i < height, Mem (point limit h) b ∧ ¬d.same r (point limit h)}
  have u : P.Nonempty := by
    obtain ⟨a,v,w⟩ := q
    obtain ⟨i,h,rfl⟩ := (cut_iff limit proper.le _).mp (earlier p v)
    exact ⟨i,_,v,w⟩
  obtain ⟨h,l,n⟩ := wellFounded_lt.min_mem P u
  refine ⟨_,l,fun a v => ?_,n⟩
  obtain ⟨i,t,rfl⟩ := (cut_iff limit proper.le _).mp (earlier (earlier p l) v)
  exact by_contra fun e => wellFounded_lt.not_lt_min P ⟨_,below_first p l v,e⟩
    ((point_mem limit _ _).mp v)

theorem unique (l : Mem r rows) (p : d.selected r a) (q : d.selected r b) : a = b := by
  rcases row_cases (earlier l p.1) (earlier l q.1) with t|t|t
  · exact (p.2.2 (q.2.1 _ t)).elim
  · exact t
  · exact (q.2.2 (p.2.1 _ t)).elim

theorem selected_lose (l : Mem r rows) (p : d.selected r b) (s : Bool) :
    d.lose s r ↔ hitSide s r b d.date := by
  constructor
  · rintro (⟨a,_,q,t⟩|⟨_,q,_⟩)
    · exact unique l q p ▸ t
    · exact (p.2.2 (q _ p.1)).elim
  · exact fun h => .inl ⟨b,p.1,p,h⟩

theorem picked (l : Mem r rows) (p : d.selected r b) : ∃ s, d.lose s r := by
  suffices ∃ s, hitSide s r b d.date from
    this.imp fun s q => (selected_lose l p s).mpr q
  by_cases m : Predicts r true b d.date
  · by_cases e : side b = oneObj limit
    · exact ⟨true, .inl ⟨m, fun w => zero_ne_one limit (Eq.trans (Eq.symm w) e)⟩⟩
    · exact ⟨false, .inl ⟨m,e⟩⟩
  · by_cases e : side b = zeroObj limit
    · exact ⟨true,.inr ⟨m,fun w => zero_ne_one limit (e.symm.trans w)⟩⟩
    · exact ⟨false,.inr ⟨m,e⟩⟩

variable {s : Bool}

theorem loses_now (l : Mem r (sheet n).size) (p : Live r) (f : (sheet n).free r)
    (v : (sheet n).lose s r) (h : Mem t time) (a : ¬ Mem t (stamp n)) :
    RowAt ((sheet n).bans s) r t :=
  row_bans.mpr ⟨l,h,.inr ⟨p,f,a,v⟩⟩

theorem marked {s} (p : RowAt ((sheet m).bans s) r t) (q : m < n) :
    ¬ (sheet n).free r := by
  intro a
  have u := a _ (row_bans.mp p).2.1
  have v := (previous s).mpr ⟨m,q,p⟩
  cases s
  · exact u.1 v
  · exact u.2 v

theorem origin (p : Lost s (pair r t)) :
    ∃ m, Mem r (sheet m).size ∧ Mem t time ∧ Live r ∧ (sheet m).free r ∧
      ¬Mem t (stamp m) ∧ (sheet m).lose s r := by
  obtain ⟨m,e⟩ := p
  induction m using WellFoundedLT.induction with
  | ind m ih =>
    obtain ⟨l,u,q|q⟩ := row_bans.mp e
    · obtain ⟨k,t,v⟩ := (previous s).mp q
      exact ih k t v
    · exact ⟨_,l,u,q⟩

theorem still_free (p : (sheet m).free r) (h : n < m) : (sheet n).free r := by
  have q (s) (i : Obj height) (v : RowAt ((sheet n).old s) r i) : False := by
    obtain ⟨k,t,u⟩ := (previous s).mp v
    exact marked u (t.trans h) p
  exact fun _ _ => ⟨q false _,q true _⟩

theorem spared (p : (sheet m).free r) (h : n < m) (l : Mem r (sheet n).size)
    (v : Live r) : (sheet n).correctTo r r := by
  by_contra q
  have a := (size n).of_mem l
  obtain ⟨b,w⟩ := mismatch a q
  obtain ⟨s,y⟩ := picked a w
  exact marked (loses_now l v (still_free p h) y (date n)
    (mt (obj_mem limit n n).mp (lt_irrefl n))) h p

theorem positive_diagonal_of_success {P} (c : Mem r rows) (p : Visit.Probe r k) (v : Visit.names k P)
    (h : ∀ s, Success (Lost s) (wholeRow r)) : positive (diagonal limit) P := by
  apply (guess_iff c p v).mpr
  intro z w
  obtain ⟨a,l⟩ := below c
  obtain ⟨b,u⟩ := below w
  let n := max a b
  have r₀ : Mem r (sheet n).size := bound_mono (le_max_left a b) _ l
  have z₀ : Mem z (sheet n).size := bound_mono (le_max_right a b) _ u
  have safe (s : Bool) {i t} (y : RowAt ((sheet i).bans s) r t) : False :=
    (h s).2 _ (mem_tagSupport.mpr ⟨_,(row_bans.mp y).2.1,rfl⟩) ⟨i,y⟩
  have free (j : Coding.Stage) : (sheet j).free r := by
    have e (s : Bool) (t) (q : RowAt ((sheet j).old s) r t) : False := by
      obtain ⟨i,_,y⟩ := (previous s).mp q
      exact safe s y
    exact fun _ _ => ⟨e false _,e true _⟩

  have live : Live r := ⟨k,p.2.1,p⟩
  by_contra m
  have correct := spared (free (next limit n)) (next_gt limit n) r₀ live
  have e := (rejected_read (tables n).2 r₀ z₀).mpr m
  have a : (sheet n).lose false r := .inr ⟨rfl,correct,z,z₀,e⟩
  exact safe false (loses_now r₀ live (free n) a (date n) (mt (obj_mem limit n n).mp (lt_irrefl n)))

theorem survives {P} (c : Matches (Lost false) Yes r) (p : Visit.Probe r k)
    (v : Visit.names k P) (h : positive (diagonal limit) P) (s : Bool) :
    Success (Lost s) (wholeRow r) := by
  refine ⟨valid_row c.1, fun x u z => ?_⟩
  obtain ⟨t,w,rfl⟩ := mem_tagSupport.mp u
  obtain ⟨m,l,_,_,_,_,q⟩ := origin z
  rcases q with ⟨b,d,sel,_⟩|⟨_,_,j,a,o⟩
  · have y := (c.flag d (stamp_time m)).trans yes_iff
    exact sel.2.2 ⟨y.mp,y.mpr⟩
  · exact (rejected_read (tables m).2 l a).mp o ((guess_iff c.1 p v).mp h j ((size m).of_mem a))

end OrdinalRecursion.Splitting.Friedman.Balance
