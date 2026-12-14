module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Box
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Select
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Support.Trace

@[expose] public section

namespace OrdinalRecursion.Long.Support
open Order Ordinal Schedule High

universe u
variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {L : ObjRel4 β} {O : ObjRel4 β} {T : Ordinal.{u} → Ordinal.{u}}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}

variable (d : Displays h) (l : CofBelow β)
  {z H i D q k U V w x a s g P R F Y Z : Obj β}

def AllBelow (g P R q : Obj β) : Prop :=
  ∀ k, Mem k g → Mem (Eval.pair q k) P → Mem (Eval.pair q k) R

def Overflow (a s g P R : Obj β) :=
  ∃ q, Mem q s ∧ AllBelow g P R q ∧ HasRank d l a (Eval.pair q g)

noncomputable def passed (h : IsSuccLimit β) (s g F P R : Obj β) :=
  select h s fun q => Mem q F ∧ AllBelow g P R q

def Verified (O : ObjRel4 β) (a s Y : Obj β) :=
  ∃ g F P R, (∀ x, Mem x s → Mem x g) ∧
    Tabulate 0 false (Conflict d l O) a s F ∧ Tabulate 1 true (HasRank d l) a g P ∧
    Tabulate 1 true (Removed d l O) a g R ∧ ¬Overflow d l a s g P R ∧
    Y = passed h s g F P R

section
variable {A S G J B C Q M : Γ → Obj β}

theorem all_test (hg : Simple v G) (hp : Simple v B) (hr : Simple v C) (hq : Simple v Q) :
    Bounded Mem v (fun w => AllBelow (G w) (B w) (C w) (Q w)) := by
  have z := Eval.simple_pair hq.lift Term.last.simple
  exact hg.ball ((z.mem hp.lift).implies (z.mem hr.lift))

theorem overflow_test (ha : Simple v A) (hs : Simple v S) (hg : Simple v G)
    (hp : Simple v B) (hr : Simple v C) :
    SigmaOne Mem v (fun w => Overflow d l (A w) (S w) (G w) (B w) (C w)) := by
  have f := all_test hg.lift hp.lift hr.lift Term.last.simple
  have a := (rank_native d l).on_simple ha.lift (Eval.simple_pair Term.last.simple hg.lift)
  exact ((SigmaOne.matrix (Term.last.simple.mem hs.lift)).conj ((SigmaOne.matrix f).conj a)).ex

theorem simple_passed (hs : Simple v S) (hg : Simple v G) (hf : Simple v J)
    (hp : Simple v B) (hr : Simple v C) :
    Simple v (fun w => passed h (S w) (G w) (J w) (B w) (C w)) :=
  simple_select h hs ((Term.last.simple.mem hf.lift).conj
    (all_test hg.lift hp.lift hr.lift Term.last.simple))

theorem verified_strict (env : Batch.Environment h l L O)
    (ha : Simple v A) (hs : Simple v S) (hy : Simple v M) :
    SigmaTwo Mem v (fun w => Verified d l O (A w) (S w) (M w)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have g := (Term.last (v := v)).lift.lift.lift.simple
  have f := (Term.last (v := Bind v)).lift.lift.simple
  have p := (Term.last (v := Bind (Bind v))).lift.simple
  have r := (Term.last (v := Bind (Bind (Bind v)))).simple
  have a := ha.lift.lift.lift.lift
  have s := hs.lift.lift.lift.lift
  have c := s.ball (Term.last.simple.mem g.lift)
  have u := tabulate_strict h l 0 false (conflict_native d l env) a s f
  have m := tabulate_strict h l 1 true (rank_native d l) a g p
  have b := tabulate_strict h l 1 true (removed_native d l env) a g r
  have j := overflow_test d l a s g p r
  have y := hy.lift.lift.lift.lift.eq (simple_passed (h := h) s g f p r)
  exact ((SigmaOne.strict (.matrix c)).conj (u.conj (m.conj (b.conj
    ((SigmaTwo.rejection j).conj (SigmaOne.strict (.matrix y))))))).ex.ex.ex.ex

end

theorem mem_passed :
    Mem q (passed h s g F P R) ↔ Mem q s ∧ Mem q F ∧ AllBelow g P R q :=
  mem_select h s (((Term.coord 0).simple.mem (Term.param F).simple).conj
    (all_test (Term.param g).simple (Term.param P).simple
      (Term.param R).simple (Term.coord 0).simple))

theorem tab_pair {A : Obj β → Obj β → Prop}
    (p : Tabulate 1 true A a g P) (y : Mem q g) (z : Mem k g) :
    Mem (Eval.pair q k) P ↔ A a (Eval.pair q k) := by
  have e : Mem (Eval.pair q k) (Box 1 g) := pair_prod.mpr ⟨y, z⟩
  rw [p.2, and_iff_right e]
  rfl

theorem rank_eq (p : d.Read l D q x) :
    HasRank d l (args D z H i) (Eval.pair q k) ↔
      ∃ y, OrderType.Index (Batch.clip h l (fst (snd x))) y k := by
  apply ranked d l
  rwa [args, fst_pair]

theorem cell_covered (p : d.Read l D q x)
    (a : Tabulate 1 true (HasRank d l) (args D z H i) g P)
    (b : Tabulate 1 true (Removed d l O) (args D z H i) g R)
    (qg : Mem q g) (ok : AllBelow g P R q) (kg : Mem k g)
    {y : Obj β} (e : OrderType.Index (Batch.clip h l (fst (snd x))) y k) :
    O z H i y :=
  (removed_iff d l p e).mp ((tab_pair b qg kg).mp (ok k kg
    ((tab_pair a qg kg).mpr ((rank_eq d l p).mpr ⟨_, e⟩))))

end OrdinalRecursion.Long.Support
