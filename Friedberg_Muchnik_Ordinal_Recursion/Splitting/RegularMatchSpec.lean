module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PairChoice
public import Friedberg_Muchnik_Ordinal_Recursion.Single.Short

namespace OrdinalRecursion.Splitting.RegularMatch

@[expose] public section

open Ordinal Order High Addresses Single

universe u
variable {β κ : Ordinal.{u}}

/-- Unboundedness in the projectum. -/
def Wide (W : Obj β) := ∀ b, Cut (projectum β) b → ∃ y, Mem y W ∧ ¬ Mem y b

theorem not_wide_native (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) :
    Native1 Mem (fun W : Obj β => ¬ Wide W) := by
  have a := (@Term.coord (Obj β) 1 0).lift
  have v := Term.last (v := coords (α := Obj β) 1)
  refine .matrix (((Term.param (point h (Matched.proper h l))).simple.ball
    (a.simple.bex (Bounded.mem .last v.lift).neg)).neg)

def Limits (E : Obj β → Obj β → Prop) (L : ObjRel4 β) (z i W ν B a : Obj β) : Prop :=
  ∀ j b t U X, Mem j ν → TripleAt B j b t → E b U → L z i t X →
    ∀ y, Mem y (meet (meet W U) X) → Mem y a

def LegalAt (h : IsSuccLimit β) (κ : Ordinal.{u}) (E : Obj β → Obj β → Prop)
    (L : ObjRel4 β) (z C a : Obj β) : Prop :=
  (∃ data, C = blank h data ∧ a = zeroObj h) ∨
  ∃ data i W ν B, C = Eval.quintuple data i W ν B ∧ RequestOK h κ i W ν B ∧
    Cut (projectum β) a ∧ Limits E L z i W ν B a

def Legal (h : IsSuccLimit β) (κ : Ordinal.{u}) (E : Obj β → Obj β → Prop)
    (L : ObjRel4 β) (z C : Obj β) : Prop :=
  ∃ a, LegalAt h κ E L z C a

structure Answer (h : IsSuccLimit β) (κ : Ordinal.{u}) (E : Obj β → Obj β → Prop)
    (L : ObjRel4 β) (z i W ν B s Y : Obj β) : Prop where
  exposure : Cut (sigmaOneCof β) s
  subset : Y.val ⊆ W.val
  live : ∀ X, L z i s X → Y.val ⊆ X.val
  singleton : ∀ x y, Mem x Y → Mem y Y → x = y
  small : ¬Wide Y
  empty : ∀ X, L z i s X → (Y = zeroObj h ↔ ¬Wide (meet W X))
  avoids : ∀ j b t U, Mem j ν → TripleAt B j b t → E b U → ∀ y, Mem y Y → ¬Mem y U
  row : Y ≠ zeroObj h → ∃ r, Cut κ r ∧ ∀ y, Mem y Y → Row h κ y r

structure Solution (h : IsSuccLimit β) (hp : projectum β < β) (κ : Ordinal.{u})
    (E : Obj β → Obj β → Prop) (L : ObjRel4 β) (P : ObjRel4 β) (z : Obj β)
    (A : Obj β → Obj β → Prop) (M : ObjRel3 β) : Prop where
  live : Live h κ L
  rejection : Native3 Mem (fun n G X => ¬M n G X)
  single : ∀ n G X Y, M n G X → M n G Y → X = Y
  rule : NameRule (RecordRule.ByName E M)
  step : ∀ n G, (∃ X, M n G X) ↔ ∃ C, P z n G C ∧ Legal h κ E L z C
  shape : ∀ n G X, M n G X → ∃ C s Y w,
    X = Eval.pairTriple C s Y w ∧ P z n G C ∧ Legal h κ E L z C ∧
    (∀ data, C = blank h data → s = zeroObj h ∧ Y = zeroObj h)
  answer : ∀ n G data i W ν B s Y w, Cut (kappa β) n →
    NameRule.Pass (RecordRule.ByName E M) (point h hp) n G →
    M n G (Eval.pairTriple (Eval.quintuple data i W ν B) s Y w) → Answer h κ E L z i W ν B s Y
  native : ∀ i, Native1 Mem (A i)
  below : ∀ i y, A i y → Cut (projectum β) y
  account : ∀ i y, Cut (projectum β) y →
    (¬A i y ↔ y = oneObj h ∨ ∃ n data W ν B s Y w,
      RecordRule.Record (point h hp) E M n
        (Eval.pairTriple (Eval.quintuple data i W ν B) s Y w) ∧
        Mem y Y)

theorem Legal.blank (h : IsSuccLimit β) (κ : Ordinal.{u}) (E : Obj β → Obj β → Prop)
    (L : ObjRel4 β) (z data : Obj β) :
    Legal h κ E L z (Single.blank h data) :=
  ⟨_, Or.inl ⟨data, rfl, rfl⟩⟩

theorem Legal.requestOK {h : IsSuccLimit β} {κ : Ordinal.{u}} {E : Obj β → Obj β → Prop}
    {L : ObjRel4 β} {z data i W ν B : Obj β}
    (e : Legal h κ E L z (Eval.quintuple data i W ν B)) : RequestOK h κ i W ν B := by
  obtain ⟨_, (⟨d, eq, _⟩ | ⟨d, j, U, μ, D, eq, p, _⟩)⟩ := e
  · exact (blank_ne_request h d data i W ν B eq.symm).elim
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Eval.quintuple_eq.mp eq
    exact p

variable {E : Obj β → Obj β → Prop} {L : ObjRel4 β} {z data i W ν B : Obj β}

theorem Legal.short (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (hd : projectumCof β = projectum β) (e : Presentation E)
    (live : Live h κ L) (ok : RequestOK h κ i W ν B) (hν : Cut (kappa β) ν)
    (small : ∀ j b t U X, Mem j ν → TripleAt B j b t → E b U → L z i t X →
      ¬Wide (meet (meet W U) X)) : Legal h κ E L z (Eval.quintuple data i W ν B) := by
  obtain ⟨δ,hδ,rfl⟩ := (cut_iff h ((kappa_spec h).1.trans (projectum_le h)) ν).mp hν
  have hd' := (short_cut h hδ).trans_eq hd.symm
  have hp := Matched.proper h l
  let A := fun j a => Cut δ j ∧ Cut (projectum β) a ∧ ∃ b t U X,
    TripleAt B j b t ∧ E b U ∧ L z i t X ∧ ∀ y, Mem y (meet (meet W U) X) → Mem y a
  have n : Native2 Mem A := by
    have c := @Term.coord (Obj β) 2
    have b := Term.last (v := coords (α := Obj β) 2)
    have t := Term.last (v := Bind (coords (α := Obj β) 2))
    have u := Term.last (v := Bind (Bind (coords (α := Obj β) 2)))
    have X := Term.last (v := Bind (Bind (Bind (coords (α := Obj β) 2))))
    have slot := bounded_tripleAt (.param B) (c 0).lift.lift.lift.lift b.lift.lift.lift t.lift.lift
    have sub := (((Term.param W).simple.meet u.lift.simple).meet X.simple).ball
      (Bounded.mem .last (c 1).lift.lift.lift.lift.lift)
    have stage := live.native.apply (.param z) (.param i) t.lift.lift Term.last
    have g := (SigmaOne.matrix slot).conj ((e.native.apply b.lift.lift.lift u.lift).conj
      (stage.conj (SigmaOne.matrix sub)))
    exact (SigmaOne.matrix
        (Bounded.cut h ((short_cut h hδ).le.trans hp.le) (c 0))).conj
      ((SigmaOne.matrix (Bounded.cut h hp.le (c 1))).conj g.ex.ex.ex.ex)
  have total : ∀ j, Cut δ j → ∃ a, A j a := by
    intro j hj
    obtain ⟨b,hb,t,ht,m⟩ := ok.2.2.2.2.1 j hj
    obtain ⟨U,eu,_⟩ := e.total b hb
    obtain ⟨X,r,_⟩ := live.total z i t ht
    have q := small j b t U X hj m eu r
    unfold Wide at q
    push Not at q
    obtain ⟨a,c,y⟩ := q
    exact ⟨a,hj,c,b,t,U,X,m,eu,r,y⟩
  obtain ⟨a,ha,all⟩ := bounded_witnesses h hd' n (fun _ _ m => m.1) (fun _ _ m => m.2.1) total
  refine ⟨a,.inr ⟨data,i,W,_,B,rfl,ok,ha,?_⟩⟩
  intro j b t U X hj m eu r y my
  obtain ⟨b',⟨_,_,a',t',V,Y,m',ev,p,sub⟩,lt⟩ := all j hj
  obtain ⟨rfl,rfl⟩ := m.unique ok.2.2 m'
  obtain rfl := e.list.single _ _ _ eu ev
  obtain rfl := (live.total z i t (live.time _ _ _ _ r)).unique r p
  exact ((ZFSet.isOrdinal_toZFSet _).mem ha).isTransitive.mem_trans (sub y my) lt

end

end OrdinalRecursion.Splitting.RegularMatch
