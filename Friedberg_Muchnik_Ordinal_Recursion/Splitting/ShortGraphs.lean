module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Supports
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Collection
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.WholeGraphs

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

open Restriction

variable {P : Obj β} {F : Obj β → Obj β → Prop} {A : Obj β → Prop}
  {p : Obj β → Obj β → Obj β → Prop}

theorem ShortSupport.collects (h : IsSuccLimit β) (s : ShortSupport P) :
    LocalCollection.Collects P := fun _ n => s.collect h n

theorem short_positive (h : IsSuccLimit β) (a : Native1 Mem A) :
    Native1 Mem (fun P => ShortSupport P ∧ ∀ x, Mem x P → A x) :=
  bounded_forall_on h (short_native h) (fun _ s => s.collects h) (.coord 0) (a.apply .last)

theorem ShortSupport.certificate (h : IsSuccLimit β) (s : ShortSupport P) (u : FunctionalOn F P)
    (b : Matrix3 p) (e : ∀ x y, F x y ↔ ∃ w, p x y w) (G : Obj β) :
    ExactGraph F P G ↔ ∃ B, Cert p P G B := by
  obtain ⟨B, rows⟩ := (s.collects h).rows b (fun x m => by
    obtain ⟨y,t,_⟩ := u x m
    exact ⟨y,(e _ _).mp t⟩)
  constructor
  · intro g
    refine ⟨B, ?_, ?_⟩
    · intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := (g z).mp hz
      obtain ⟨a, ha, w, hw, ok⟩ := rows x hx
      obtain rfl := (u x hx).unique hy ((e x a).mpr ⟨w, ok⟩)
      exact ⟨x,hx,y,ha,w,hw,ok,rfl⟩
    intro x hx
    obtain ⟨a, ha, w, hw, ok⟩ := rows x hx
    exact ⟨a,ha,w,hw,ok,(g _).mpr ⟨x,hx,a,(e _ _).mpr ⟨w,ok⟩,rfl⟩⟩
  rintro ⟨U,v,t⟩ z
  constructor
  · intro m
    obtain ⟨x,r,y,_,w,_,f,q⟩ := v z m
    exact ⟨x,r,y,(e _ _).mpr ⟨w,f⟩,q⟩
  rintro ⟨x,r,y,k,rfl⟩
  obtain ⟨a,_,w,_,m,q⟩ := t x r
  exact (u x r).unique ((e _ _).mpr ⟨w,m⟩) k ▸ q

theorem ShortSupport.graph (h : IsSuccLimit β) (s : ShortSupport P) (n : Native2 Mem F)
    (f : FunctionalOn F P) : ∃! G, ExactGraph F P G := by
  obtain ⟨p,b,e⟩ := n.matrix3 h
  obtain ⟨B,r⟩ := (s.collects h).rows b (fun x m => by
    obtain ⟨y,t,_⟩ := f x m
    exact ⟨y,(e _ _).mp t⟩)
  let box : Obj β := ⟨ZFSet.prod P.val B.val, (S_rudClosed _).prod P.property B.property⟩
  obtain ⟨G,g⟩ := Bounded.separate (p := Bit p B P)
    (bit_bounded b (.param B) (.param P) (.coord 0)) box
  have ok : ExactGraph F P G := by
    refine (s.certificate h f b e G).mpr ⟨B,fun z m => ((g z).mp m).2,?_⟩
    intro x m
    obtain ⟨y,t,w,v,a⟩ := r x m
    exact ⟨y,t,w,v,a,(g _).mpr ⟨ZFSet.pair_mem_prod.mpr ⟨m,t⟩,x,m,y,t,w,v,a,rfl⟩⟩
  exact ⟨G,ok,fun _ q => exactGraph_unique q ok⟩

def ShortGraph (F : Obj β → Obj β → Prop) (P G : Obj β) :=
  ShortSupport P ∧ FunctionalOn F P ∧ ExactGraph F P G

def ShortImage (F : Obj β → Obj β → Prop) (P I : Obj β) :=
  ShortSupport P ∧ FunctionalOn F P ∧ ∀ y, Mem y I ↔ ∃ x, Mem x P ∧ F x y

theorem shortGraph_native (h : IsSuccLimit β) (n : Native2 Mem F)
    (u : ∀ x y z, F x y → F x z → y = z) : Native2 Mem (ShortGraph F) := by
  obtain ⟨p,b,e⟩ := n.matrix3 h
  have D := @Term.coord (Obj β) 2 0
  have G := @Term.coord (Obj β) 2 1
  have m := (SigmaOne.matrix (cert_bounded b Term.last D.lift G.lift)).ex
  refine (((short_native h).apply D).conj m).congr ?_
  intro w
  refine and_congr_right fun a => ?_
  constructor
  · rintro ⟨B,v,t⟩
    have f : FunctionalOn F (w 0) := by
      intro x hx
      obtain ⟨y,_,z,_,q,_⟩ := t x hx
      have c := (e x y).mpr ⟨z,q⟩
      exact ⟨y,c,fun z k => u _ z _ k c⟩
    exact ⟨f,(a.certificate h f b e _).mpr ⟨B,v,t⟩⟩
  exact fun ⟨f,g⟩ => (a.certificate h f b e _).mp g

theorem ShortSupport.image (h : IsSuccLimit β) (s : ShortSupport P) (n : Native2 Mem F)
    (f : FunctionalOn F P) : ∃! I, ShortImage F P I := by
  obtain ⟨G,g,_⟩ := s.graph h n f
  obtain ⟨B,r⟩ := s.collect h n (fun x m => (f x m).exists)
  let Q := fun y => ∃ x, Mem x P ∧ RowAt G x y
  have q : Bounded Mem (coords 1) (fun w => Q (w 0)) :=
    (Term.param P).simple.bex (.rowAt (.param G) .last (Term.coord 0).lift)

  obtain ⟨I,m⟩ := Bounded.separate (p := Q) q B
  have v (y) : Mem y I ↔ ∃ x, Mem x P ∧ F x y := by
    rw [m]
    constructor
    · rintro ⟨_,x,hx,k⟩
      obtain ⟨a,_,b,t,e⟩ := (g _).mp k
      obtain ⟨rfl,rfl⟩ := Eval.pair_eq.mp e
      exact ⟨x,hx,t⟩
    rintro ⟨x,hx,t⟩
    obtain ⟨b,k,c⟩ := r x hx
    obtain rfl := (f x hx).unique t c
    exact ⟨k,x,hx,(g _).mpr ⟨x,hx,y,t,rfl⟩⟩
  exact ⟨I,⟨s,f,v⟩,fun _ w => obj_ext fun y => (w.2.2 y).trans (v y).symm⟩

theorem shortImage_native (h : IsSuccLimit β) (n : Native2 Mem F)
    (u : ∀ x y z, F x y → F x z → y = z) : Native2 Mem (ShortImage F) := by
  have D := @Term.coord (Obj β) 2 0
  have I := @Term.coord (Obj β) 2 1
  have G := Term.last (v := coords (α := Obj β) 2)
  have t := Term.last (v := Bind (coords (α := Obj β) 2))
  have a := I.lift.simple.ball (D.lift.lift.simple.bex
    (Bounded.rowAt G.lift.lift .last t.lift))
  have b := D.lift.simple.ball (I.lift.lift.simple.bex
    (Bounded.rowAt G.lift.lift t.lift .last))
  have z := (shortGraph_native h n u).apply D.lift G
  refine (z.conj (.matrix (a.conj b))).ex.congr ?_
  intro w
  constructor
  · rintro ⟨G,⟨s,f,g⟩,r,t⟩
    refine ⟨s,f,fun y => ⟨?_,?_⟩⟩
    · intro m
      obtain ⟨x,d,q⟩ := r y m
      obtain ⟨i,_,j,v,k⟩ := (g _).mp q
      obtain ⟨rfl,rfl⟩ := Eval.pair_eq.mp k
      exact ⟨x,d,v⟩
    rintro ⟨x,d,c⟩
    obtain ⟨z,m,p⟩ := t x d
    obtain ⟨i,_,j,v,k⟩ := (g _).mp p
    obtain ⟨rfl,rfl⟩ := Eval.pair_eq.mp k
    exact u x z y v c ▸ m
  rintro ⟨s,f,e⟩
  obtain ⟨G,g,_⟩ := s.graph h n f
  refine ⟨G,⟨s,f,g⟩,?_,?_⟩
  · intro y m
    obtain ⟨x,d,c⟩ := (e y).mp m
    exact ⟨x,d,(g _).mpr ⟨x,d,y,c,rfl⟩⟩
  intro x d
  obtain ⟨y,c,_⟩ := f x d
  exact ⟨y,(e y).mpr ⟨x,d,c⟩,(g _).mpr ⟨x,d,y,c,rfl⟩⟩

end OrdinalRecursion.Splitting
