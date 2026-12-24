module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ExclusionTruth

namespace OrdinalRecursion.Splitting.Friedman.Visit

@[expose] public section

open Ordinal Order High Coding

universe u

open Decision

structure Data where
  n : Obj height.{u}
  N : Obj height
  flags : Obj height
  past : Obj height
  eval : Slot → Obj height

namespace Data

variable {Γ : Type (u + 1)} {σ : Scope Γ (Obj height.{u})} {Z : Γ → Data.{u}}
  {A G X R V T U : Γ → Obj height} {d : Data.{u}} {a r t x y z H : Obj height.{u}}

structure SimpleData (σ : Scope Γ (Obj height.{u})) (Z : Γ → Data.{u}) : Prop where
  n : Simple σ (fun w => (Z w).n)
  N : Simple σ (fun w => (Z w).N)
  flags : Simple σ (fun w => (Z w).flags)
  past : Simple σ (fun w => (Z w).past)
  eval : ∀ j, Simple σ (fun w => (Z w).eval j)

theorem SimpleData.lift (s : SimpleData σ Z) :
    SimpleData (Bind σ) (fun w => Z w.1) :=
  ⟨s.n.lift,s.N.lift,s.flags.lift,s.past.lift,fun i => (s.eval i).lift⟩

theorem constant (d : Data.{u}) : SimpleData σ (fun _ => d) :=
  ⟨(Term.param _).simple,(Term.param _).simple,(Term.param _).simple,(Term.param _).simple,
    fun _ => (Term.param _).simple⟩

noncomputable def span (d : Data.{u}) := code d.N time

def Active (d : Data.{u}) (G a : Obj height) := ∃ y, Mem y d.span ∧ RowAt G a y

def Ready (d : Data.{u}) (a : Obj height) :=
  side a = zeroObj limit ∧ ∀ t, Mem t time → ¬RowAt d.flags a t

def EligibleBefore (d : Data.{u}) (r : Obj height) :=
  side r = oneObj limit ∧
    ∀ a, Mem a r → ∀ t, Mem t time → RowAt d.flags a t → Predicts r true a t

def EligibleNow (d : Data.{u}) (G r : Obj height) :=
  d.EligibleBefore r ∧ ∀ a, Mem a r → d.Active G a → Predicts r true a d.n

noncomputable def delta (d : Data.{u}) (a G : Obj height) :=
  Long.select limit d.N (fun r => Mem a r ∧ d.EligibleNow G r ∧ Predicts r true a d.n)

def Tested (d : Data.{u}) (r : Obj height) :=
  d.EligibleBefore r ∧ Test r ∧
    ∃ z, Mem z d.N ∧ Mem (Eval.quintuple r (wholeRow r) (wholeRow r) (wholeRow r) z) (d.eval .test)

def Action (d : Data.{u}) (a G r t : Obj height) :=
  d.Ready a ∧ ((∃ u, Mem u time ∧ ¬Mem t u ∧ RowAt G a (code r u)) ∨
    (¬d.Active G a ∧ Mem r (d.delta a (cut a G))))

def Banned (d : Data.{u}) (a G r t : Obj height) :=
  RowAt d.past r t ∨ (¬Mem t d.n ∧ (d.Tested r ∨ ∃ b, Mem b a ∧ d.Action b G r t))

noncomputable def bans (d : Data.{u}) (a G : Obj height) :=
  Long.select limit (block d.N) (fun x => d.Banned a G (fst x) (snd x))

theorem SimpleData.span (s : SimpleData σ Z) : Simple σ (fun w => (Z w).span) :=
  Long.simple_packOrd limit cof_below s.N (Term.param _).simple

theorem SimpleData.active (s : SimpleData σ Z) (g : Simple σ G) (a : Simple σ A) :
    Bounded Mem σ (fun w => (Z w).Active (G w) (A w)) :=
  s.span.bex (Short.simple_row g.lift a.lift Term.last.simple)

theorem SimpleData.ready (s : SimpleData σ Z) (a : Simple σ A) :
    Bounded Mem σ (fun w => (Z w).Ready (A w)) :=
  ((simple_side a).eq (Term.param _).simple).conj ((Term.param time).simple.ball
    (Short.simple_row s.flags.lift a.lift Term.last.simple).neg)

theorem SimpleData.before (s : SimpleData σ Z) (r : Simple σ R) :
    Bounded Mem σ (fun w => (Z w).EligibleBefore (R w)) := by
  have a := (Term.last (v := σ)).lift.simple
  exact ((simple_side r).eq (Term.param _).simple).conj (r.ball ((Term.param time).simple.ball
    ((Short.simple_row s.flags.lift.lift a Term.last.simple).implies
      (bounded_predicts true r.lift.lift a Term.last.simple))))

theorem SimpleData.eligible (s : SimpleData σ Z) (g : Simple σ G) (r : Simple σ R) :
    Bounded Mem σ (fun w => (Z w).EligibleNow (G w) (R w)) :=
  (s.before r).conj (r.ball ((s.lift.active g.lift Term.last.simple).implies
    (bounded_predicts true r.lift Term.last.simple s.n.lift)))

theorem SimpleData.delta (s : SimpleData σ Z) (a : Simple σ A) (g : Simple σ G) :
    Simple σ (fun w => (Z w).delta (A w) (G w)) :=
  Long.simple_select limit (P := fun w r =>
    Mem (A w) r ∧ (Z w).EligibleNow (G w) r ∧ Predicts r true (A w) (Z w).n) s.N
    ((a.lift.mem Term.last.simple).conj ((s.lift.eligible g.lift Term.last.simple).conj
      (bounded_predicts true Term.last.simple a.lift s.n.lift)))

theorem SimpleData.tested (s : SimpleData σ Z) (r : Simple σ R) :
    Bounded Mem σ (fun w => (Z w).Tested (R w)) := by
  have b := simple_wholeRow r.lift
  exact (s.before r).conj ((bounded_test r).conj (s.N.bex
    ((Eval.simple_quintuple r.lift b b b Term.last.simple).mem (s.eval .test).lift)))

theorem SimpleData.action (s : SimpleData σ Z) (a : Simple σ A) (g : Simple σ G)
    (r : Simple σ R) (t : Simple σ T) :
    Bounded Mem σ (fun w => (Z w).Action (A w) (G w) (R w) (T w)) :=
  (s.ready a).conj (((Term.param time).simple.bex
    ((t.lift.mem Term.last.simple).neg.conj (Short.simple_row g.lift a.lift
      (Long.simple_packOrd limit cof_below r.lift Term.last.simple)))).disj
      ((s.active g a).neg.conj (r.mem (s.delta a (Decision.simple_cut a g)))))

theorem SimpleData.banned (s : SimpleData σ Z) (a : Simple σ A) (g : Simple σ G)
    (r : Simple σ R) (t : Simple σ T) :
    Bounded Mem σ (fun w => (Z w).Banned (A w) (G w) (R w) (T w)) :=
  (Short.simple_row s.past r t).disj ((t.mem s.n).neg.conj ((s.tested r).disj
    (a.bex (s.lift.action Term.last.simple g.lift r.lift t.lift))))

theorem SimpleData.bans (s : SimpleData σ Z) (a : Simple σ A) (g : Simple σ G) :
    Simple σ (fun w => (Z w).bans (A w) (G w)) :=
  Long.simple_select limit (P := fun w x => (Z w).Banned (A w) (G w) (fst x) (snd x))
    (Long.simple_product s.N (Term.param time).simple)
    (s.lift.banned a.lift g.lift (simple_fst Term.last.simple) (simple_snd Term.last.simple))

theorem mem_delta :
    Mem r (d.delta a H) ↔ Mem r d.N ∧ Mem a r ∧ d.EligibleNow H r ∧ Predicts r true a d.n :=
  Long.mem_select limit _ ((Bounded.mem (.param a) (.coord 0)).conj
    (((constant d).eligible (Term.param H).simple (Term.coord 0).simple).conj
      (bounded_predicts true (Term.coord 0).simple (Term.param a).simple (Term.param d.n).simple)))

theorem mem_bans :
    Mem x (d.bans a H) ↔ Mem x (block d.N) ∧ d.Banned a H (fst x) (snd x) :=
  Long.mem_select limit _ ((constant d).banned (Term.param a).simple (Term.param H).simple
    (simple_fst (Term.coord 0).simple) (simple_snd (Term.coord 0).simple))

theorem row_bans :
    RowAt (d.bans a H) r t ↔ Mem r d.N ∧ Mem t time ∧ d.Banned a H r t := by
  rw [RowAt,mem_bans,fst_pair,snd_pair]
  exact (and_congr ZFSet.pair_mem_prod Iff.rfl).trans and_assoc

end Data

end
end OrdinalRecursion.Splitting.Friedman.Visit
