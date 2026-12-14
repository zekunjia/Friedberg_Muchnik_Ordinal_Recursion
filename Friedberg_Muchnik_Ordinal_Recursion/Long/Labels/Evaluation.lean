module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Box
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Hit
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Read
import Mathlib.Tactic.FinCases
@[expose] public section

namespace OrdinalRecursion.Long
open Order Ordinal Schedule High

universe u
variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {L : ObjRel4 β} {O : ObjRel4 β} {T : Ordinal.{u} → Ordinal.{u}}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}

structure Evaluator (h : IsSuccLimit β) where
  mat : Obj β → Obj β → Obj β → Obj β → Obj β → Prop
  test : Bounded Mem (coords 5) (fun w => mat (w 0) (w 1) (w 2) (w 3) (w 4))
  correct : ∀ e P U V, codedTable h e P (ops h).empty U V ↔ ∃ w, mat e P U V w

theorem evaluator (h : IsSuccLimit β) : Nonempty (Evaluator h) := by
  have n : Native4 Mem (fun e P U V => codedTable h e P (ops h).empty U V) :=
    (codedTable_spec h).1.apply (.coord 0) (.coord 1) (.param (ops h).empty)
      (.coord 2) (.coord 3)
  obtain ⟨p, b, g⟩ := n.packed h
  refine ⟨⟨fun a b c d e => p ![a, b, c, d, e], ?_, g⟩⟩
  refine b.subst (f := fun w : Fin 5 → Obj β => ![w 0, w 1, w 2, w 3, w 4]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i <;> exact .coord _

theorem Evaluator.simple (e : Evaluator h) {A P U V W : Γ → Obj β}
    (a : Simple v A) (p : Simple v P) (u : Simple v U) (r : Simple v V) (f : Simple v W) :
    Bounded Mem v (fun w => e.mat (A w) (P w) (U w) (V w) (W w)) := by
  refine e.test.subst_simple (f := fun w => ![A w, P w, U w, V w, W w]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact a
  · exact p
  · exact u
  · exact r
  · exact f

namespace Labels
variable (t : Labels h l ρ) (d : Displays h) (e : Evaluator h)

def Argument (y b i a : Obj β) :=
  ∃ M, Mem M (Marked.carrier h l) ∧ ∃ N, Mem N (Marked.carrier h l) ∧ t.Spec y b i a M N

noncomputable def oracle (u : Input β) (y b : Obj β) :=
  let r := t.birth u y b
  branch t.AboveKappa (row h l y b r) (column h l y b r (t.col u r))

def Compute (u : Input β) (y b q : Obj β) :=
  ∃ a c U V w, t.Argument y b u.src a ∧ d.Read l u.display a c ∧
    d.ReadTriple l u.display q U V w ∧ e.mat c (t.oracle u y b) U V w

def ProgramAt (p x : Obj β) :=
  t.Compute d e (Input.unpack p) (fst x) (fst (snd x)) (snd (snd x))

def Computed (u : Input β) (M : Obj β) :=
  Tabulate 2 true (t.ProgramAt d e) u.pack u.bound M

section
variable {U : Γ → Input β} {Y B Q I A M : Γ → Obj β}

theorem argument_test (y : Simple v Y) (b : Simple v B) (i : Simple v I) (a : Simple v A) :
    Bounded Mem v (fun w => t.Argument (Y w) (B w) (I w) (A w)) :=
  (Term.param (Marked.carrier h l)).simple.bex
    ((Term.param (Marked.carrier h l)).simple.bex (t.simple_spec y.lift.lift b.lift.lift
      i.lift.lift a.lift.lift (Term.last (v := v)).lift.simple Term.last.simple))

theorem simple_oracle (u : Input.SimpleFields v U) (y : Simple v Y) (b : Simple v B) :
    Simple v (fun w => t.oracle (U w) (Y w) (B w)) := by
  have r := t.simple_birth u y b
  exact simple_branch (const_bounded h t.AboveKappa) (simple_row h l y b r)
    (simple_column h l y b r (t.simple_col u r))

theorem compute_test (u : Input.SimpleFields v U) (y : Simple v Y) (b : Simple v B)
    (q : Simple v Q) : SigmaOne Mem v (fun w => t.Compute d e (U w) (Y w) (B w) (Q w)) := by
  have a := (Term.last (v := v)).simple
  have c := (Term.last (v := Bind v)).simple
  have x := (Term.last (v := Bind (Bind v))).simple
  have r := (Term.last (v := Bind (Bind (Bind v)))).simple
  have s := t.argument_test y.lift b.lift u.src.lift a
  have f := d.simple_read l u.display.lift.lift a.lift c
  have m := d.simple_readTriple l u.display.lift.lift.lift.lift.lift
    q.lift.lift.lift.lift.lift x.lift.lift r.lift Term.last.simple
  have g := e.simple c.lift.lift.lift (t.simple_oracle u y b).lift.lift.lift.lift.lift
    x.lift.lift r.lift Term.last.simple
  exact ((SigmaOne.matrix s).lift.lift.lift.lift.conj
    (f.lift.lift.lift.conj (m.conj (.matrix g)))).ex.ex.ex.ex.ex

theorem program_native : Native2 Mem (t.ProgramAt d e) := by
  have x := (@Term.coord (Obj β) 2 1).simple
  exact t.compute_test d e (Input.simple_unpack (Term.coord 0).simple)
    (simple_fst x) (simple_fst (simple_snd x)) (simple_snd (simple_snd x))

theorem computed_test (u : Input.SimpleFields v U) (m : Simple v M) :
    SigmaTwo Mem v (fun w => t.Computed d e (U w) (M w)) :=
  tabulate_strict h l 2 true (t.program_native d e) u.pack u.bound m
end

theorem computed_exists (u : Input β) (c : Cut (projectum β) u.bound) :
    ∃! M, t.Computed d e u M :=
  tabulate_total h l 2 true (t.program_native d e) _ c

variable {y : Block β} {b : Set.Iio ρ} {i a : Obj β}

theorem argument_iff : t.Argument (blockObj h y) (t.labelObj b) i a ↔
    t.Valid y b ∧ i = boolObj h (t.source y b) ∧ a = blockObj h (t.arg y b) := by
  constructor
  · rintro ⟨_, _, _, _, p⟩
    obtain ⟨g, f, c, _⟩ := t.spec_iff.mp p
    exact ⟨g, f, c⟩
  · rintro ⟨g, rfl, rfl⟩
    exact ⟨_, (t.reports_small _ _).1, _, (t.reports_small _ _).2, t.spec g⟩

theorem computed_iff {u : Input β} {M y b q : Obj β} (m : t.Computed d e u M)
    (hy : Mem y u.bound) (hb : Mem b u.bound) (hq : Mem q u.bound) :
    Mem (Eval.triple y b q) M ↔ t.Compute d e u y b q := by
  have p : Mem (Eval.triple y b q) (Box 2 u.bound) := pair_prod.2 ⟨hy, pair_prod.2 ⟨hb, hq⟩⟩
  rw [m.2, and_iff_right p]
  simp only [SignedProp, ↓reduceIte, ProgramAt, Input.unpack_pack, Eval.triple, fst_pair, snd_pair]

end Labels

end OrdinalRecursion.Long
