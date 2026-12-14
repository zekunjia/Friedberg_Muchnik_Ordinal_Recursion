module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Birth
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Issue
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Pass
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Ready
import Mathlib.Tactic.FinCases
@[expose] public section

namespace OrdinalRecursion.Short
open Order Ordinal Schedule Addresses Single High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

variable {E : Obj β → Obj β → Prop} {h l} (B : Base h l)

def Key (E : Obj β → Obj β → Prop) (n k : Obj β) : Prop :=
  ∃ X, B.cat.entry n X ∧ ((Thin h X ∧ E k X) ∨ (¬Thin h X ∧ E k (zeroObj h)))

noncomputable def selectThin (t : StrictCofinalityIndex β) : Obj β := by
  classical
  exact if Thin h (B.cat.value t) then B.cat.value t else zeroObj h

theorem key_iff (t : StrictCofinalityIndex β) (k : Obj β) :
    Key B E (obj h t) k ↔ E k (selectThin B t) := by
  simp only [Key, B.cat.read]
  constructor
  · rintro ⟨_, rfl, ⟨p, e⟩ | ⟨p, e⟩⟩ <;> simp [selectThin, p, e]
  · intro e
    refine ⟨_, rfl, ?_⟩
    unfold selectThin at e
    split at e
    · exact .inl ⟨by assumption, e⟩
    · exact .inr ⟨by assumption, e⟩

theorem Key.thin {t : StrictCofinalityIndex β} {k : Obj β} (p : Key B E (obj h t) k) :
    ThinKey h E k := by
  obtain ⟨_, _, ⟨d, e⟩ | ⟨_, e⟩⟩ := p
  · exact ⟨_, e, d⟩
  · exact ⟨_, e, fun x m => (mem_not_zero h x m).elim, fun x m => (mem_not_zero h x m).elim⟩

theorem key_test (e : Presentation E) : StrictGraph Mem (Key B E) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have t := @Term.coord (Obj β) 2
  have a := thin_test h l (Term.last (v := coords 2))
  exact ((B.cat.strict.apply (t 0).lift .last).conj (SigmaOne.strict
    (((SigmaOne.matrix a).conj (e.native.apply (t 1).lift .last)).disj
      ((SigmaOne.matrix a.neg).conj (e.native.apply (t 1).lift (.param (zeroObj h))))))).ex

def AtBirth (h : IsSuccLimit β) (l : CofBelow β) (n G r b v : Obj β) :=
  (b = n ∧ v = r) ∨ (b ≠ n ∧ v = marker (cell h l G b))

def Ready (E : Obj β → Obj β → Prop) (n H G i a b v e U V w : Obj β) : Prop :=
  Available h l n G a b ∧ B.mat e (testRow h l v) U V w ∧ ¬Error h l E n H G i U V

def ChoiceAt (E : Obj β → Obj β → Prop)
    (n H G k r i a b v e U V w u C : Obj β) : Prop :=
  (Ready B E n H G i a b v e U V w ∧
    Issue h l n G k i r (tailSet h l U r)
      (packet k i (oneObj h) (oneObj h) a r b u) C) ∨
  (¬Ready B E n H G i a b v e U V w ∧
    C = blank h (packet k i (oneObj h) (zeroObj h) a r b u))

def PrimaryAt (E : Obj β → Obj β → Prop) (n H G k r C : Obj β) : Prop :=
  ∃ e U V w u a j i b v, B.On n e ∧ B.QueryAt n U V w ∧ E u U ∧
    a = clockLabel h l n ∧ Source h l a j ∧ Opposite h j i ∧
    Born h l n G a b ∧ AtBirth h l n G r b v ∧ ChoiceAt B E n H G k r i a b v e U V w u C

section
variable {Γ : Type (u + 1)} {s : Scope Γ (Obj β)}
  {n H G k r i a b v e U V w u C : Γ → Obj β}

theorem atBirth_test (hn : Term s n) (hg : Term s G) (hr : Term s r)
    (hb : Term s b) (hv : Term s v) :
    Bounded Mem s (fun z => AtBirth h l (n z) (G z) (r z) (b z) (v z)) := by
  unfold AtBirth marker
  fm_cells

theorem matrix_test (he : Term s e) (hv : Term s v) (hu : Term s U)
    (hz : Term s V) (hw : Term s w) :
    Bounded Mem s (fun z => B.mat (e z) (testRow h l (v z)) (U z) (V z) (w z)) := by
  refine B.test.subst_simple (f := fun z => ![e z, testRow h l (v z), U z, V z, w z]) ?_
  rintro _ ⟨j, rfl⟩
  fin_cases j
  · exact he.simple
  · exact simple_testRow h l hv
  · exact hu.simple
  · exact hz.simple
  · exact hw.simple

theorem choice_test (p : Presentation E) (hn : Term s n) (hh : Term s H)
    (hg : Term s G) (hk : Term s k) (hr : Term s r) (hi : Term s i)
    (ha : Term s a) (hb : Term s b) (hv : Term s v) (he : Term s e)
    (hu : Term s U) (hz : Term s V) (hw : Term s w) (ht : Term s u) (hc : Term s C) :
    SigmaTwo Mem s (fun z => ChoiceAt B E (n z) (H z) (G z) (k z) (r z)
      (i z) (a z) (b z) (v z) (e z) (U z) (V z) (w z) (u z) (C z)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have pos := available_test h l hn hg ha hb
  have mat := matrix_test B he hv hu hz hw
  have err := error_test h l p hn hh hg hi hu hz
  have first := (SigmaOne.strict (.matrix pos)).conj
    ((SigmaOne.strict (.matrix mat)).conj (.rejection err))
  have second := ((SigmaOne.matrix pos.neg).disj ((SigmaOne.matrix mat.neg).disj err)).congr
    (q := fun z => ¬ Ready B E (n z) (H z) (G z) (i z) (a z) (b z) (v z)
      (e z) (U z) (V z) (w z)) (by intro z; simp only [Ready, not_and_or, not_not])
  have d := packet_simple hk hi (.param (oneObj h)) (.param (oneObj h)) ha hr hb ht
  have y := packet_simple hk hi (.param (oneObj h)) (.param (zeroObj h)) ha hr hb ht
  have yes := issue_test h l hn hg hk hi hr (simple_tail h l hu hr) d hc
  have no := hc.simple.eq (Eval.simple_pair y (Term.param (zeroObj h)).simple)
  exact (first.conj yes.strict).disj (second.conj (.matrix no)).strict

end

end OrdinalRecursion.Short
