module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularMatchTests
public import Friedberg_Muchnik_Ordinal_Recursion.Single.Realize

@[expose] public section

namespace OrdinalRecursion.Splitting.LowPriority

open Ordinal Order ZFSet High Addresses Single OrderType

universe u
variable {β : Ordinal.{u}}

structure Size (β : Ordinal.{u}) where
  big : Obj β → Prop
  test : Bounded Mem (coords 1) (fun w => big (w 0))
  upward : ∀ {X Y}, X.val ⊆ Y.val → Below Y → big X → big Y
  empty : ∀ X, (∀ x, ¬ Mem x X) → ¬ big X
  large : ∀ X, Below X → ∀ f : Set.Iio (projectum β) → Set.Iio (projectum β),
    StrictMono f → (∀ i, i.val ≤ (f i).val) → (∀ i, (f i).val.toZFSet ∈ X.val) → big X

def Allowed (h : IsSuccLimit β) (D : Size β) (E : Obj β → Obj β → Prop)
    (L : ObjRel4 β) (z C : Obj β) : Prop :=
  (∃ a, C = blank h a) ∨
  ∃ a i W ν B, C = Eval.quintuple a i W ν B ∧ RequestOK h (kappa β) i W ν B ∧
    Cut (kappa β) ν ∧ ∀ j b t U X, Mem j ν → TripleAt B j b t → E b U → L z i t X →
      ¬D.big (meet (meet W U) X)

structure Reply (h : IsSuccLimit β) (D : Size β) (E : Obj β → Obj β → Prop)
    (L : ObjRel4 β) (z i W ν B s Y : Obj β) : Prop where
  exposure : Cut (sigmaOneCof β) s
  subset : Y.val ⊆ W.val
  nonempty : ∀ X, L z i s X → D.big (meet W X) → Y ≠ zeroObj h
  avoids : ∀ j b t U, Mem j ν → TripleAt B j b t → E b U → ∀ y, Mem y Y → ¬ Mem y U
  row : Y ≠ zeroObj h → ∃ r, Cut (kappa β) r ∧ ∀ y, Mem y Y → Row h (kappa β) y r

structure Machine (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (D : Size β) (E : Obj β → Obj β → Prop) (L P : ObjRel4 β) (z : Obj β)
    (A : Obj β → Obj β → Prop) (M : ObjRel3 β) : Prop where
  live : Live h (kappa β) L
  rule : NameRule (RecordRule.ByName E M)
  step : ∀ n G C, P z n G C → Allowed h D E L z C → ∃ X, M n G X
  shape : ∀ n G X, M n G X → ∃ C s Y w,
    X = Eval.pairTriple C s Y w ∧ P z n G C ∧
    (∀ data, C = blank h data → s = zeroObj h ∧ Y = zeroObj h)
  answer : ∀ n G data i W ν B s Y w, Cut (kappa β) n →
    NameRule.Pass (RecordRule.ByName E M) (point h (Matched.proper h l)) n G →
    M n G (Eval.pairTriple (Eval.quintuple data i W ν B) s Y w) → Reply h D E L z i W ν B s Y
  native : ∀ i, Native1 Mem (A i)
  below : ∀ i y, A i y → Cut (projectum β) y
  account : ∀ i y, Cut (projectum β) y →
    (¬A i y ↔ y = oneObj h ∨ ∃ n data W ν B s Y w,
      RecordRule.Record (point h (Matched.proper h l)) E M n
        (Eval.pairTriple (Eval.quintuple data i W ν B) s Y w) ∧
        Mem y Y)

theorem Size.bounded (D : Size β) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a : Γ → Obj β}
    (u : Simple v a) : Bounded Mem v (fun w => D.big (a w)) := by
  refine D.test.subst_simple (f := fun w _ => a w) ?_
  rintro _ ⟨_, rfl⟩
  exact u

noncomputable def singularSize (h : IsSuccLimit β) (l : CofBelow β) : Size β where
  big X := LongEnough X (point h (l.proper h))
  test := OrderType.bounded_longEnough h l (.coord 0) (.param _)
  upward := by
    intro X Y s b e
    exact not_not.mp fun no => (not_full_iff h l b).mpr no (full_of_sub h l s b
      (not_not.mp fun t => (not_full_iff h l (fun _ a => b (s a))).mp t e))
  empty := by
    intro X k e
    have b : Below X := fun _ m => (k _ (show Mem (objOfMem (y := X) m) X from m)).elim
    obtain ⟨J, j⟩ := (longEnough_iff_injection h l b (projectum_mCardinal h (l.proper h))).mp e
    obtain ⟨x, m, _⟩ := j.1 (zeroObj h) ((cut_point h _).mpr (projectum_limit h).pos)
    exact k x m
  large := by
    intro X b f mono _ all
    apply not_not.mp
    intro small
    apply (not_full_iff h l b).mpr small
    apply (OrderType.fullSupport_iff h l b).mpr
    refine (OrderType.length_le h l _).eq_of_not_lt ?_
    intro lt
    let j : Set.Iio (projectum β) := ⟨OrderType.length X, lt⟩
    let z := point h ((f j).property.trans_le (projectum_le h))
    obtain ⟨w, t, _⟩ := OrderType.index_total h l b (show Mem z X from all j)
    have ge := OrderType.rank_lower h l b mono all j t
    have small : w.val ∈ j.val.toZFSet := (OrderType.index_range h l).1 ⟨z, t⟩
    exact mem_irrefl _ (ge small)

noncomputable def regularSize (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β) : Size β where
  big := RegularMatch.Wide
  test := (Term.param (point h (Matched.proper h l))).simple.ball
    ((@Term.coord (Obj β) 1 0).lift.simple.bex
      (Bounded.mem .last (Term.last (v := coords (α := Obj β) 1)).lift).neg)
  upward := by
    intro X Y s _ e b c
    obtain ⟨x, m, t⟩ := e b c
    exact ⟨x,s m,t⟩
  empty := by
    intro X k e
    obtain ⟨x, m, _⟩ := e (zeroObj h) ((cut_point h _).mpr (projectum_limit h).pos)
    exact k x m
  large := by
    intro X _ f _ m all b c
    obtain ⟨a, p, rfl⟩ := (cut_iff h (projectum_le h) b).mp c
    let i : Set.Iio (projectum β) := ⟨a, p⟩
    exact ⟨point h ((f i).property.trans_le (projectum_le h)), all i,
      fun z => (m i).not_gt ((point_mem h _ _).mp z)⟩

variable {E A : Obj β → Obj β → Prop} {L P : ObjRel4 β} {M : ObjRel3 β} {z : Obj β}

theorem singular_machine (h : IsSuccLimit β) (l : CofBelow β) (e : Presentation E)
    (m : Solution h l (kappa β) E L P z A M) :
    Machine h l.1 (singularSize h l) E L P z A M := by
  refine ⟨m.live, m.rule, ?_, ?_, ?_, m.native, m.below, m.account⟩
  · intro n G C p a
    refine (m.step n G).mpr ⟨C,p,?_⟩
    rcases a with ⟨d,rfl⟩|⟨d,i,W,ν,B,rfl,ok,v,sm⟩
    · exact .blank h _ E L z d
    refine Legal.short h l ((kappa_le h).trans_lt l.2) e m.live ok v ?_
    intro j b t U X m r q y
    have hW := below_domain h l (kappa_spec h).1 ok.2.1
    exact (not_full_iff h l (fun _ s => hW (mem_meet.mp
      (mem_meet.mp (show Mem (objOfMem (y := meet (meet W U) X) s) _ from s)).1).1)).mpr
      (sm _ _ _ _ _ m r q y)
  · intro n G X a
    obtain ⟨C,s,Y,w,t,p,_,b⟩ := m.shape _ _ _ a
    exact ⟨C,s,Y,w,t,p,b⟩
  · intro n G a i W ν B s Y w c g t
    have b := m.answer _ _ _ _ _ _ _ _ _ _ c g t
    refine ⟨b.exposure,b.subset,?_,b.avoids,b.row⟩
    intro X r k e
    have below : Below (meet W X) := by
      intro x u
      have s := (mem_meet.mp (show Mem (objOfMem (y := meet W X) u) (meet W X) from u)).2
      exact RegularMatch.within (m.live.domain _ _ _ _ r _ s)
    exact (not_full_iff h l below).mp ((b.empty X r).mp e) k

theorem regular_machine (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (d : projectumCof β = projectum β) (e : Presentation E)
    (m : RegularMatch.Solution h (Matched.proper h l) (kappa β) E L P z A M) :
    Machine h l (regularSize h l) E L P z A M := by
  refine ⟨m.live, m.rule, ?_, ?_, ?_, m.native, m.below, m.account⟩
  · intro n G C p a
    refine (m.step n G).mpr ⟨C,p,?_⟩
    rcases a with ⟨a,rfl⟩|⟨a,i,W,ν,B,rfl,ok,v,sm⟩
    · exact .blank h _ E L z a
    exact RegularMatch.Legal.short h l d e m.live ok v sm
  · intro n G X a
    obtain ⟨C,s,Y,w,t,p,_,b⟩ := m.shape _ _ _ a
    exact ⟨C,s,Y,w,t,p,b⟩
  · intro n G a i W ν B s Y w c g t
    have b := m.answer _ _ _ _ _ _ _ _ _ _ c g t
    exact ⟨b.exposure,b.subset,fun _ r k e => (b.empty _ r).mp e k,b.avoids,b.row⟩

end OrdinalRecursion.Splitting.LowPriority
