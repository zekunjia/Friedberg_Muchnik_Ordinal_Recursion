module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ExclusionSearch
public import Friedberg_Muchnik_Ordinal_Recursion.Long.SlotBound
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanActivation

namespace OrdinalRecursion.Splitting.Friedman.Visit

@[expose] public section

open Ordinal Order High Coding

universe u

open Decision

namespace Data

variable {Γ : Type (u + 1)} {σ : Scope Γ (Obj height.{u})} {Z : Γ → Data.{u}}
  {A G X R V T U : Γ → Obj height} {d : Data.{u}} {a r t x y z H : Obj height.{u}}

structure Good (d : Data.{u}) : Prop where
  bound : Cut alpha d.N
  date : Mem d.n Friedman.time
  truth : ∀ j, Truth j d.N (d.eval j)

variable {W U P Δ τ : Obj height.{u}}

theorem reserves_iff {M : Obj height.{u}} (c : Cut alpha M) (m : Mem W (alphabet M)) :
    Reserves Δ x r τ W ↔ Reserved Δ x r τ W := by
  constructor
  · intro p v s h
    simpa only [fst_pair,snd_pair] using p _ h
  · intro p v h
    obtain ⟨_,_,rfl,_⟩ := productObj_iff.mp ((mem_words_iff (block_small c)).mp m _ h)
    rw [fst_pair,snd_pair]
    exact p _ _ h

theorem Good.arm (b : Good d) (m : Mem a d.N) (i : Bool) :
    d.Arm i a H r τ U ↔ SearchArm (Program (.factor i) a) dependencies a (predictionAt a)
      (d.bans a H) d.N d.n (d.delta a H) r τ U := by
  constructor
  · rintro ⟨W,w,V,v,Q,q,z,c,g,e,k,t⟩
    exact ⟨W,V,Q,z,w,v,q,c,g,((b.truth _).read m v q q c).mp e,k,
      (reserves_iff b.bound (mem_candidates.mp w).1).mp t⟩
  · rintro ⟨W,V,Q,z,w,v,q,c,g,e,k,t⟩
    exact ⟨W,w,V,v,Q,q,z,c,g,((b.truth _).read m v q q c).mpr e,k,
      (reserves_iff b.bound (mem_candidates.mp w).1).mpr t⟩

theorem Good.seek (b : Good d) (m : Mem a d.N) (l : Mem r d.N) :
    d.Seek a H r τ ↔ Search (Program .source a) (fun i => Program (.factor i) a)
      dependencies a (predictionAt a) (d.bans a H) d.N d.n (d.delta a H) r τ := by
  have e := alphabet_row b.bound l
  constructor
  · rintro ⟨U,u,V,v,z,c,t,g,k⟩
    refine ⟨fun i => if i then V else U,z,c,((b.truth _).read m e u v c).mp t,?_,?_⟩
    · intro i
      cases i
      · exact u
      · exact v
    · intro i
      cases i
      · exact (b.arm m false).mp g
      · exact (b.arm m true).mp k
  · rintro ⟨U,z,c,t,g,k⟩
    exact ⟨_,g false,_,g true,z,c,((b.truth _).read m e (g false) (g true) c).mpr t,
      (b.arm m false).mpr (k false),(b.arm m true).mpr (k true)⟩

theorem Good.tested (b : Good d) (l : Mem r d.N) :
    d.Tested r ↔ d.EligibleBefore r ∧ Test r ∧
      ∃ z, Mem z d.N ∧ Output (Program .test r) (wholeRow r) (zeroObj limit) z := by
  have e := alphabet_row b.bound l
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  exact exists_congr fun z => and_congr_right fun c => (b.truth .test).read l e e e c

theorem Good.span_cut (b : Good d) : Cut (projectum height) d.span :=
  Long.packOrd_small limit cof_below (row_cut b.bound) (row_cut ((cut_point limit _).mpr one_lt_alpha))

theorem Good.in_span (b : Good d) (m : Mem a d.N) : Mem a d.span :=
  Long.mem_packOrd limit cof_below (row_cut b.bound)
    (row_cut ((cut_point limit _).mpr one_lt_alpha)) m

theorem Good.code_span (b : Good d) (m : Mem r d.N) (t : Mem τ time) : Mem (code r τ) d.span :=
  Long.packOrd_mem limit cof_below (row_cut b.bound)
    (row_cut ((cut_point limit _).mpr one_lt_alpha)) m t

theorem Good.solves (b : Good d) : Solves d.Choose d.span d.span d.orders :=
  Long.solves limit cof_below b.span_cut
    ((constant d).choose (Term.coord 0).simple (Term.coord 1).simple (Term.coord 2).simple)

theorem Good.choice (b : Good d) (m : Mem a d.N) (p : RowAt d.orders a (code r τ))
    (h : Mem r d.N) (t : Mem τ time) :
    d.Ready a ∧ d.Admissible a (cut a d.orders) r τ := by
  obtain ⟨g,u,c,v,e,q,l⟩ := ((b.solves.row (b.in_span m)).mp p).2.2.1
  obtain ⟨rfl,rfl⟩ := code_inj (b.bound.of_mem h) (time_row t) (b.bound.of_mem c) (time_row e) q
  exact ⟨g,l⟩

theorem Good.unique (b : Good d) (m : Mem a d.N)
    (p : RowAt d.orders a x) (q : RowAt d.orders a y) : x = y :=
  Long.First.unique limit b.span_cut ((b.solves.row (b.in_span m)).mp p).2
    ((b.solves.row (b.in_span m)).mp q).2

theorem Good.acts (b : Good d) (m : Mem a d.N) (ready : d.Ready a)
    (h : Mem r d.N) (t : Mem τ time) (u : d.Admissible a (cut a d.orders) r τ) :
    d.Active d.orders a := by
  obtain ⟨x,p,_⟩ := Long.first_of_exists limit b.span_cut
    (P := d.Possible a (cut a d.orders)) ⟨_,b.code_span h t,ready,r,h,τ,t,rfl,u⟩
  exact ⟨x,p.1,(b.solves.row (b.in_span m)).mpr ⟨p.1,p⟩⟩

end Data

end
end OrdinalRecursion.Splitting.Friedman.Visit
