module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularMatchGenuine

namespace OrdinalRecursion.Splitting.RegularMatch

@[expose] public section

open Ordinal Order High Addresses Single

universe u
variable {β κ : Ordinal.{u}}

open Matched NativeRun Tame Eval

variable {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β} {hk : κ ≤ projectum β}
  {E U : Obj β → Obj β → Prop}

namespace Engine

variable {D : Engine h l hk E U} {P F : ObjRel4 β}
  {n G z t s H R V L q Q r y x M N W b i X Y w ν B data : Obj β}

theorem request (a : D.Reached F z n G)
    (m : D.Installed F z n G (pairTriple (quintuple data i W ν B) s Y w)) :
    D.Real F z n G w ∧ cmd w = quintuple data i W ν B ∧
      ∃ R, D.Result z n G w R ∧ s = fst R ∧ Y = snd R := by
  obtain ⟨w',R,e,g,r⟩ := unpack_install m
  unfold book at e
  split at e
  · rename_i blanked
    obtain ⟨⟨u,_⟩,_⟩ := pairTriple_eq.mp e
    rw [←u,quintuple,snd_pair] at blanked
    exact (blank_ne_request h data data i W ν B (congrArg (pair data) blanked.symm)).elim
  · rename_i active
    obtain ⟨⟨u,q,t⟩,rfl⟩ := pairTriple_eq.mp e
    exact ⟨⟨a,g,active⟩,u.symm,_,r,q,t⟩

theorem side_eq (e : cmd w = quintuple data i W ν B) : side w = i := by
  rw [side,e,quintuple,field,field,snd_pair,fst_pair]

theorem book_eq (a : D.Real F z n G w) (e : cmd w = quintuple data i W ν B) :
    book h w R = pairTriple (quintuple data i W ν B) (fst R) (snd R) w := by
  rw [book, ite_eq_right a.2.2,e]

variable (c : Prepared h κ E D.Lives P F)
  (fix : ∀ x, U z x ↔ ¬ D.Genuine F z x)

include c fix

theorem correct (hd : projectumCof β = projectum β) (a : D.Reached F z n G)
    (m : D.Installed F z n G (pairTriple (quintuple data i W ν B) s Y w)) :
    Answer h κ E D.Lives z i W ν B s Y := by
  obtain ⟨p,e,R,r,rfl,rfl⟩ := request a m
  obtain ⟨_,_,_,_,_,u,g,k,l⟩ := real_info c p
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := quintuple_eq.mp (e.symm.trans u)
  have no : ¬U z (issue n G w) := fun d => (fix _).mp d (genuine.mpr p)
  have v : fst (ticket n G w) = W := by
    simp only [ticket,e,triple,quintuple,fst_pair,snd_pair,field]
  have t : field 1 (ticket n G w) = snd (fst w) := by
    simp only [ticket,triple,field,fst_pair,snd_pair]
  rw [← side_eq e, ←v]
  exact D.answer hd r no (t.symm ▸ k) (by rw [v,side_eq e]; exact g)
    (by rw [v,t,side_eq e]; exact l)

theorem account (i y : Obj β) (cy : Cut (projectum β) y) :
    ¬ D.Oracle z i y ↔ y = oneObj h ∨ ∃ n data W ν B s Y w,
      RecordRule.Record (carrier h l) E (D.Installed F z) n
        (pairTriple (quintuple data i W ν B) s Y w) ∧ Mem y Y := by
  rw [D.oracle_iff z i cy]
  apply or_congr_right
  constructor
  · rintro ⟨q,Q,t,m,e,no⟩
    have real : D.Genuine F z (pair i Q) := Classical.byContradiction fun b => no ((fix _).mpr b)
    obtain ⟨n,G,w,eq,p⟩ : ∃ n G w, pair i Q = issue n G w ∧ D.Real F z n G w :=
      ⟨_,_,_,real.1,real.2⟩
    obtain ⟨rfl,rfl⟩ := pair_eq.mp eq
    obtain ⟨d,j,W,ν,B,u,_⟩ := real_info c p
    obtain rfl := side_eq u
    obtain ⟨R,r,_⟩ := D.result_total z n G w
    have o := occurs_iff.mpr ⟨G,p.1,install p.2.1 r⟩
    rw [book_eq p u] at o
    exact ⟨_,_,_,_,_,_,_,_,o,D.reply_exact r e m⟩
  · rintro ⟨n,d,W,ν,B,s,Y,w,o,my⟩
    obtain ⟨G,a,b⟩ := occurs_iff.mp o
    obtain ⟨p,eq,R,r,rfl,rfl⟩ := request a b
    obtain ⟨q,_,e,_,_,m⟩ := D.reply_info r
    rw [←side_eq eq]
    exact ⟨q,_,_,(m _).mp my,e,fun g => (fix _).mp g (genuine.mpr p)⟩

theorem solution (hd : projectumCof β = projectum β) :
    Solution h (proper h l) κ E D.Lives P z (D.Oracle z) (D.Installed F z) :=
  ⟨D.live,(rejection c).apply (.param z) (.coord 0) (.coord 1) (.coord 2),
    fun _ _ _ _ => install_single c, rule c z, step c z, fun _ _ _ => shape c,
    fun _ _ _ _ _ _ _ _ _ _ hn a m => correct c fix hd ⟨hn,a⟩ m,
    D.oracle_native z,fun _ _ u => u.1,account c fix⟩

end Engine

/-- At regular projectum the matching gives singleton or empty answers,
even when all projectum many rows are available. -/
theorem uniform (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (hd : projectumCof β = projectum β) (hk : κ ≤ projectum β) (e : Presentation E) :
    ∃ L, Live h κ L ∧ ∀ P, Strict P → ∃ z A M, Solution h (proper h l) κ E L P z A M := by
  have u := universalTable_spec h
  obtain ⟨D⟩ := engine h l hk e (FixedPoint.native h u)
  refine ⟨D.Lives,D.live,?_⟩
  intro P p
  obtain ⟨F,c⟩ := prepare h l hk e D.live p
  obtain ⟨z,f⟩ := FixedPoint.fixed h u (Engine.genuine_bad c)
  exact ⟨z,_,_,Engine.solution c f hd⟩

theorem realize (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (hd : projectumCof β = projectum β) (hk : κ ≤ projectum β) (e : Presentation E)
    {P : ObjRel4 β} (p : Strict P) :
    ∃ L z A M, Solution h (proper h l) κ E L P z A M := by
  obtain ⟨L,_,a⟩ := uniform h l hd hk e
  exact ⟨L,a P p⟩

end

end OrdinalRecursion.Splitting.RegularMatch
