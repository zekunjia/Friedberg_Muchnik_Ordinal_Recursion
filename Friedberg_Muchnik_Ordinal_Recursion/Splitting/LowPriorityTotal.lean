module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPriorityProgram
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularMatch
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.StrictEnumeration
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.WindowBounds

@[expose] public section

namespace OrdinalRecursion.Splitting.LowPriority

open Ordinal Order High Decision Single Addresses Eval Schedule Approximation Splitting.Priority

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  (D : Size β) (B : Windows h) {E J : Obj β → Obj β → Prop} (L : ObjRel4 β)
  {n G H z a C p Y U w y i j W : Obj β}

include h in
theorem select {R : ObjRel4 β} (s : Strict4 Mem R) :
    ∃ P, Single.Strict P ∧ (∀ z i G C, P z i G C → R z i G C) ∧
      (∀ z i G, (∃ C, R z i G C) → ∃ C, P z i G C) := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  let F x y := R (fst x) (fst (snd x)) (snd (snd x)) y
  have x := (@Term.coord (Obj β) 2 0).simple
  have f : StrictGraph Mem F := s.on_simple (simple_fst x)
    (simple_fst (simple_snd x)) (simple_snd (simple_snd x)) (Term.coord 1).simple
  obtain ⟨W, b, d, m⟩ := strict_select h f
  let P z i G C := ∃ r, W (triple z i G) r ∧ C = fst r
  refine ⟨P, ⟨?_, ?_⟩, ?_, ?_⟩
  · have t := @Term.coord (Obj β) 4
    have u := simple_triple (t 0).lift.simple (t 1).lift.simple (t 2).lift.simple
    exact (((SigmaTwo.rejection (b.on_simple u Term.last.simple)).congr fun _ => not_not).conj
      (SigmaOne.matrix ((t 3).lift.simple.eq (simple_fst Term.last.simple))).strict).ex
  · rintro z i G _ _ ⟨r,u,rfl⟩ ⟨s,v,rfl⟩
    rw [(m _ ⟨_,d _ _ u⟩).unique u v]
  · rintro z i G _ ⟨r,u,rfl⟩
    simpa only [F,triple,fst_pair,snd_pair] using d _ _ u
  · intro z i G p
    obtain ⟨r,v,_⟩ := m (triple z i G) (by simpa only [F,triple,fst_pair,snd_pair] using p)
    exact ⟨_,r,v,rfl⟩

theorem other (i : Obj β) : ∃ j, Bit h j ∧ j ≠ i := by
  by_cases e : zeroObj h = i
  · exact ⟨_,.inr rfl,e ▸ (zero_ne_one h).symm⟩
  exact ⟨_,.inl rfl,e⟩

include l in
theorem request_exists (c : Cut (projectum β) a) (m : Past n H) (i j W u : Obj β) :
    ∃ C, Request h a n H i j W u C := by
  obtain ⟨F,q⟩ := entries_exists h l c m i j
  exact ⟨_,F,q,rfl⟩

theorem cancel_exists (c : Cut (projectum β) a) (m : Past n H) (k i u : Obj β) :
    ∃ C, Cancel h l a n H k i u C := by
  obtain ⟨b,t⟩ := m.threshold h k
  obtain ⟨r,g⟩ := m.mark h
  obtain ⟨C,p⟩ := request_exists h l c m i b (block h l k b r) u
  exact ⟨C,b,r,t,g,p⟩

theorem decide_exists (e : Presentation E) (c : Cut (projectum β) a) (m : Past n H) (z Y p U : Obj β) :
    ∃ C, Decide h l D E L a z n H Y p U C := by
  by_cases q : Fills D L z (fst p) (meet (tail h l n) U)
  · obtain ⟨C,t⟩ := request_exists h l c m (fst p) n (meet (tail h l n) U) (ops h).empty
    exact ⟨C,.inr ⟨q,t⟩⟩
  obtain ⟨t,X,v,b⟩ := not_not.mp q
  obtain ⟨i,q,u⟩ := other h (fst p)
  obtain ⟨j,r⟩ := e.list.onto U
  obtain ⟨C,y⟩ := cancel_exists h l c m (fst (fst Y)) i (event p Y (pair j t))
  exact ⟨C,.inl ⟨i,j,t,X,q,u,r,v,b,y⟩⟩

theorem step_exists (e : Presentation E) (list : ListCodes J) (c : Cut (projectum β) a)
    (m : Past n H) (z G : Obj β) : ∃ C, Step h l D B E L J a z n G H C := by
  obtain ⟨x,f,_⟩ := list.total n m.time
  let Y := fst x
  let k := fst (fst Y)
  by_cases o : Cut (tau β) k
  · obtain ⟨y,v,_⟩ := B.total k n o m.time
    suffices ∀ p u U w, ∃ C, Act h l D B E L a z n G H y Y p u U w C by
      obtain ⟨C,q⟩ := this (fst (fst (snd x))) (snd (fst (snd x))) (fst (snd (snd x))) (snd (snd (snd x)))
      exact ⟨C,x,f,.inr ⟨o,y,v,q⟩⟩
    intro p u U w
    by_cases r : Current h H k y
    · by_cases g : Permit h B y Y p u ∧ Ready h l E G H p Y U w
      · obtain ⟨C,q⟩ := decide_exists h l D L e c m z Y p U
        exact ⟨C,.inr ⟨r,.inl ⟨g.1,g.2,q⟩⟩⟩
      exact ⟨_,.inr ⟨r,.inr ⟨g,rfl⟩⟩⟩
    obtain ⟨C,q⟩ := cancel_exists h l c m k (zeroObj h) (reset h k y)
    exact ⟨C,.inl ⟨r,q⟩⟩
  exact ⟨_,x,f,.inl ⟨o,rfl⟩⟩

theorem windows (h : IsSuccLimit β) (t : theta β ≤ kappa β) : ∃ B : Windows h, ∀ k n y, B.F k n y → Cut (theta β) y := by
  obtain ⟨F, g, f, s, v, m⟩ := general_window_bounds h t
  obtain ⟨b, J, r, l⟩ := theta_spec h (names h)
  obtain ⟨Q, n, e⟩ := r.rejection h
  have final (u) (a : u < tau β) : g u < theta β := by
    obtain ⟨j, p, k⟩ := v u a
    rw [← k j p le_rfl]
    exact f _ a _ p
  have ready (u) (a : u < tau β) :
      ∃ c : StrictCofinalityIndex β, ∀ j ≥ c,
        Approximation.Cell (tau β) F (point h (a.trans_le (tau_cap h))) (obj h j)
          (point h ((final u a).trans_le b)) := by
    obtain ⟨j, p, k⟩ := v u a
    refine ⟨⟨j, p⟩, fun i d => ⟨u, a, i.val, i.property, rfl, rfl, ?_⟩⟩
    exact congrArg toZFSet (k i.val i.property d)
  refine ⟨⟨Approximation.Cell (tau β) F, J, Q, s, ?_, ?_, ?_, l, n, e⟩,?_⟩
  · intro k z u p
    obtain ⟨i, a, rfl⟩ := (cut_iff h (tau_cap h) k).1 u
    obtain ⟨j, d, rfl⟩ := (cut_iff h (cap h) z).1 p
    refine ⟨point h ((f _ a _ d).trans_le b), ⟨i, a, j, d, rfl, rfl, rfl⟩, ?_⟩
    rintro y ⟨x, _, z, _, u, v, eq⟩
    obtain rfl : x = i := toZFSet_injective u
    obtain rfl : z = j := toZFSet_injective v
    exact Subtype.ext eq.symm
  · intro k u
    obtain ⟨i, a, rfl⟩ := (cut_iff h (tau_cap h) k).1 u
    exact ⟨_, (cut_point h _).2 (final _ a), ready i a⟩
  · intro j v
    obtain ⟨y, d, rfl⟩ := (cut_iff h b j).1 v
    obtain ⟨u, a, p⟩ := m y d
    exact ⟨_, (cut_point h _).2 a, _, (point_mem h _ _).2 p, ready u a⟩

  · rintro _ _ _ ⟨i,a,j,d,_,_,e⟩
    exact mem_toZFSet_iff.mpr ⟨_,f i a j d,e⟩

structure Setup (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) where
  D : Size β
  B : Windows h
  E : Obj β → Obj β → Prop
  J : Obj β → Obj β → Prop
  L : ObjRel4 β
  a : Obj β
  z : Obj β
  A : Obj β → Obj β → Prop
  M : ObjRel3 β
  P : ObjRel4 β
  small : ∀ k n y, B.F k n y → Cut (theta β) y
  short : theta β ≤ kappa β
  names : Presentation E
  list : ListCodes J
  empty : E a (zeroObj h)
  solution : Machine h l D E L P z A M
  agrees : ∀ n G C, P z n G C → Instruction h l D B E L J a z n G C
  succeeds : ∀ n G, (∃ C, Instruction h l D B E L J a z n G C) → ∃ C, P z n G C

theorem setup (s : theta β ≤ kappa β) : Nonempty (Setup h l) := by
  obtain ⟨B,b⟩ := windows h s
  obtain ⟨E,e⟩ := presentation h l.le
  obtain ⟨a,v⟩ := e.list.onto (zeroObj h)
  have r := (StrictEnumeration.repeated_minimum h).1.2
  rw [max_eq_left s] at r
  obtain ⟨J,j,f,g,m⟩ := r
  have u : ListCodes J := ⟨j,f,g,m⟩
  suffices ∃ D L, Live h (kappa β) L ∧ ∀ P, Single.Strict P →
      ∃ z A M, Machine h l D E L P z A M by
    obtain ⟨D,L,t,d⟩ := this
    obtain ⟨P,p,c,q⟩ := select h (strict_instruction h l D B e t u a)
    obtain ⟨z,A,M,w⟩ := d P p
    exact ⟨D,B,E,J,L,a,z,A,M,P,b,s,e,u,v,w,c z,q z⟩
  rcases (projectumCof_le h).eq_or_lt with d|d
  · obtain ⟨L,t,a⟩ := RegularMatch.uniform h l d (kappa_spec h).1 e
    refine ⟨regularSize h l,L,t,fun P p => ?_⟩
    obtain ⟨z,A,M,w⟩ := a P p
    exact ⟨z,A,M,regular_machine h l d e w⟩
  · obtain ⟨L,t,a⟩ := Single.uniform h ⟨l,d⟩ ((kappa_le h).trans_lt d) e
    refine ⟨singularSize h ⟨l,d⟩,L,t,fun P p => ?_⟩
    obtain ⟨z,A,M,w⟩ := a P p
    exact ⟨z,A,M,singular_machine h ⟨l,d⟩ e w⟩

end OrdinalRecursion.Splitting.LowPriority
