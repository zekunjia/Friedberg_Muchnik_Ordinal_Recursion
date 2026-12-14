module

public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.FinishRanks
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.FinishValue
import Mathlib.Tactic.FinCases

@[expose] public section

namespace OrdinalRecursion

open Order Ordinal ZFSet Pairing Decision

universe u
variable {β : Ordinal.{u}}

def Matrix4 (P : Obj β → Obj β → Obj β → Obj β → Prop) : Prop :=
  Bounded Mem (coords 4) (fun w => P (w 0) (w 1) (w 2) (w 3))

theorem Matrix4.apply {P : Obj β → Obj β → Obj β → Obj β → Prop}
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d : Γ → Obj β}
    (p : Matrix4 P) (ha : Term v a) (hb : Term v b) (hc : Term v c) (hd : Term v d) :
    Bounded Mem v (fun w => P (a w) (b w) (c w) (d w)) := by
  refine Bounded.subst p (f := fun w => ![a w, b w, c w, d w]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

namespace Schedule

variable (h : IsSuccLimit β) (l : CofBelow β)
  {f : StrictCofinalityIndex β → StrictCofinalityIndex β → StrictCofinalityIndex β → Prop}

structure Histories (h : IsSuccLimit β)
    (f : StrictCofinalityIndex β → StrictCofinalityIndex β → StrictCofinalityIndex β → Prop) where
  valid : Obj β → Obj β → Prop
  strict : StrictGraph Mem valid
  existsAt : ∀ n : StrictCofinalityIndex β, ∃ G, valid (obj h n) G
  hit : Obj β → Obj β → Obj β → Obj β → Prop
  test : Matrix4 hit
  read : ∀ n G, valid (obj h n) G → ∀ j a t, t < n →
    (hit G (obj h j) (obj h a) (obj h t) ↔ f j a t)

theorem all_dom {P : Obj β → Prop} :
    (∀ x, Mem x (domain h l) → P x) ↔ ∀ i, P (obj h i) := by
  constructor
  · exact fun p i => p _ (in_dom h l i)
  · intro p x hx
    obtain ⟨i, rfl⟩ := (in_domain h l).1 hx
    exact p i

theorem all_prior {P : Obj β → Prop} {i : StrictCofinalityIndex β} :
    (∀ x, Mem x (obj h i) → P x) ↔ ∀ j, j < i → P (obj h j) := by
  constructor
  · exact fun p j hj => p _ ((obj_mem h _ _).2 hj)
  · intro p x hx
    obtain ⟨j, hj, rfl⟩ := (within h).1 hx
    exact p _ hj

namespace Histories

variable (U : Histories h f)

def HasFinish (G j t : Obj β) : Prop :=
  ∃ a, Mem a (domain h l) ∧ U.hit G j a t

def HitBefore (k n G t : Obj β) : Prop :=
  Mem t n ∧ ∃ j, Mem j k ∧ U.HasFinish h l G j t

def Correct (k n G X : Obj β) : Prop :=
  (∀ t, Mem t X → U.HitBefore h l k n G t) ∧
  ∀ t, Mem t n → U.HitBefore h l k n G t → Mem t X

def Good (k : StrictCofinalityIndex β) (X : Obj β) : Prop :=
  ∃ n, Mem n (domain h l) ∧ ∃ G, U.valid n G ∧ U.Correct h l (obj h k) n G X

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {g j t k n x : Γ → Obj β}

theorem has_test (hg : Term v g) (hj : Term v j) (ht : Term v t) :
    Bounded Mem v (fun w => U.HasFinish h l (g w) (j w) (t w)) :=
  (Term.param (domain h l)).simple.bex (U.test.apply hg.lift hj.lift .last ht.lift)

theorem before_test (hk : Term v k) (hn : Term v n) (hg : Term v g) (ht : Term v t) :
    Bounded Mem v (fun w => U.HitBefore h l (k w) (n w) (g w) (t w)) :=
  .conj (.mem ht hn) (hk.simple.bex (U.has_test h l hg.lift .last ht.lift))

theorem correct_test (hk : Term v k) (hn : Term v n) (hg : Term v g) (hx : Term v x) :
    Bounded Mem v (fun w => U.Correct h l (k w) (n w) (g w) (x w)) := by
  have a := U.before_test h l hk.lift hn.lift hg.lift .last
  exact .conj (.ball hx a) (.ball hn (a.implies (.mem .last hx.lift)))

end

theorem good_strict (k : StrictCofinalityIndex β) : StrictPredicate Mem (U.Good h l k) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have x := @Term.coord (Obj β) 1 0
  have n := Term.last (v := coords (α := Obj β) 1)
  exact ((SigmaOne.strict (.matrix (.mem n (.param (domain h l))))).conj
    ((U.strict.apply n.lift .last).conj (SigmaOne.strict (.matrix
      (U.correct_test h l (.param (obj h k)) n.lift .last x.lift.lift)))).ex).ex

theorem good_exists (k n : StrictCofinalityIndex β) : ∃ X, U.Good h l k X ∧
    Prefix h (Priority.Higher f k) n X := by
  obtain ⟨G, w⟩ := U.existsAt n
  obtain ⟨X, x⟩ := (U.before_test h l (.param (obj h k)) (.param (obj h n))
    (.param G) (@Term.coord (Obj β) 1 0)).separate (p := U.HitBefore h l (obj h k) (obj h n) G)
      (obj h n)
  refine ⟨X, ⟨_, in_dom h l n, G, w, fun _ a => ((x _).1 a).2, fun _ a e =>
    (x _).2 ⟨a, e⟩⟩, ?_⟩
  intro z
  rw [x]
  constructor
  · rintro ⟨zn, _, i, ik, a⟩
    obtain ⟨t, tn, rfl⟩ := (within h).1 zn
    obtain ⟨j, jk, rfl⟩ := (within h).1 ik
    obtain ⟨b, hit⟩ := (ex_dom h l).1 a
    exact ⟨t, tn, ⟨j, b, jk, (U.read _ _ w _ _ _ tn).1 hit⟩, rfl⟩
  · rintro ⟨t, tn, ⟨j, b, jk, hit⟩, rfl⟩
    have m := (obj_mem h _ _).2 tn
    exact ⟨m, m, _, (obj_mem h _ _).2 jk, _, in_dom h l b, (U.read _ _ w _ _ _ tn).2 hit⟩

end Histories
end Schedule
end OrdinalRecursion
