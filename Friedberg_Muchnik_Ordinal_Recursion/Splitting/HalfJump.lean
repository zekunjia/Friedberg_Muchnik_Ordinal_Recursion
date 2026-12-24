module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Positive
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Zero
import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.Products

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Eval

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) {D X : Obj β → Prop}

theorem proper_projectum (h : IsSuccLimit β) (hc : sigmaOneCof β < β) : projectum β < β := by
  refine (projectum_le h).lt_of_ne fun e => ?_
  have low : CofBelow β := by
    unfold CofBelow projectumCof
    rw [e]
    exact ⟨hc, hc⟩
  exact (low.proper h).ne e

include h
theorem recursive_weak_oracle (hc : sigmaOneCof β < β) (nx : Native1 Mem X) :
    ∃ D, Native1 Mem D ∧ Native1 Mem (fun z => ¬ D z) ∧ Weak Mem X D := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let C := point h hc
  let a := (ops h).empty
  have lifted : Native2 Mem (fun _ x => X x) := nx.apply (.coord 1)
  obtain ⟨F, f⟩ := native_stages h lifted
  let R := fun x i => ∃ A, F a i A ∧ Mem x A
  let D := fun z => ∃ x i, z = pair x i ∧ R x i
  have nr : Native2 Mem R := by
    have t := @Term.coord (Obj β) 2
    exact ((f.native.apply (.param a) (t 1).lift .last).conj (.matrix (.mem (t 0).lift .last))).ex
  have neg : Native2 Mem (fun x i => ¬ R x i) := by
    have t := @Term.coord (Obj β) 2
    have off := Bounded.cut h hc.le (t 1)
    have lacks := ((f.native.apply (.param a) (t 1).lift .last).conj
      (.matrix (.neg (.mem (t 0).lift .last)))).ex
    apply ((SigmaOne.matrix off.neg).disj lacks).congr
    intro w
    constructor
    · rintro (bad | ⟨A, ha, no⟩) ⟨B, hb, yes⟩
      · exact bad (f.domain _ _ _ hb)
      · exact no (((f.total a _ (f.domain _ _ _ hb)).unique hb ha) ▸ yes)
    · intro no
      by_cases cut : Cut (sigmaOneCof β) (w 1)
      · obtain ⟨A, j, _⟩ := f.total a (w 1) cut
        exact .inr ⟨A, j, fun hx => no ⟨A, j, hx⟩⟩
      · exact .inl cut
  have nd : Native1 Mem (fun z => ¬ D z) := by
    have z := @Term.coord (Obj β) 1 0
    apply ((SigmaOne.matrix (Bounded.pair_format z).neg).disj neg.pack_pairs).congr
    intro w
    constructor
    · rintro (bad | ⟨x, i, eq, no⟩) ⟨y, j, e, yes⟩
      · exact bad ⟨y, j, e.symm⟩
      · obtain ⟨rfl, rfl⟩ := pair_eq.mp (eq.symm.trans e)
        exact no yes
    · intro no
      by_cases b : ∃ x i, pair x i = w 0
      · obtain ⟨x, i, e⟩ := b
        exact .inr ⟨x, i, e.symm, fun yes => no ⟨x, i, e.symm, yes⟩⟩
      · exact .inl b
  have test (x : Obj β) : X x ↔ ∃ z, Mem z (tagSupport x C) ∧ D z := by
    constructor
    · intro yes
      obtain ⟨i, A, u, m⟩ := (f.exact_union a x).mp yes
      exact ⟨_, mem_tagSupport.mpr ⟨i, f.domain _ _ _ u, rfl⟩, x, i, rfl, A, u, m⟩
    · rintro ⟨z, hz, y, j, e, A, u, m⟩
      obtain ⟨i, _, eq⟩ := mem_tagSupport.mp hz
      obtain ⟨rfl, rfl⟩ := pair_eq.mp (eq.symm.trans e)
      exact (f.exact_union a x).mpr ⟨i, A, u, m⟩
  refine ⟨D, nr.pack_pairs, nd, ⟨fun x _ _ => X x, nx.apply (.coord 0), ?_⟩,
    fun x U V => U = a ∧ V = tagSupport x C, ?_, ?_⟩
  · intro x
    exact ⟨fun yes => ⟨a, a, yes, fun z m => ((ops h).empty_spec z m).elim,
      fun z m => ((ops h).empty_spec z m).elim⟩, fun ⟨_, _, yes, _⟩ => yes⟩
  · have t := @Term.coord (Obj β) 3
    have s := simple_binary tagCode (t 0).simple (Term.param C).simple
    exact .matrix ((Bounded.eq (t 1) (.param a)).conj ((t 2).simple.eq s))
  · intro x
    refine (test x).not.trans ?_
    constructor
    · exact fun no => ⟨_, _, ⟨rfl, rfl⟩, fun z m => ((ops h).empty_spec z m).elim,
        fun z m yes => no ⟨z, m, yes⟩⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, good⟩ ⟨z, m, yes⟩
      exact good.2 z m yes

theorem native_listing_on_set (hc : sigmaOneCof β < β) :
    ∃ (B : Obj β) (L : Obj β → Obj β → Prop), Native2 Mem L ∧
      (∀ b, Mem b B → ∃! y, L b y) ∧ ∀ y, ∃ b, Mem b B ∧ L b y := by
  have hp := proper_projectum h hc
  obtain ⟨E, ne, e⟩ := names h
  obtain ⟨F, f⟩ := native_stages h ne
  let B := productObj (point h hp) (point h hc)
  let L := fun b y => ∃ i s, b = pair i s ∧ Names.Read h F i s y
  refine ⟨B, L, ?_, ?_, ?_⟩
  · have t := @Term.coord (Obj β) 2
    have i := (Term.last (v := coords (α := Obj β) 2)).lift
    have index := (t 0).lift.lift.simple.eq (simple_pair i.simple Term.last.simple)
    exact ((SigmaOne.matrix index).conj ((Names.read_native h f).apply i .last (t 1).lift.lift)).ex.ex
  · intro b m
    obtain ⟨i, s, rfl, _, _⟩ := productObj_iff.mp m
    obtain ⟨y, yes, unique⟩ := Names.read_unique h f e i s
    refine ⟨y, ⟨i, s, rfl, yes⟩, ?_⟩
    rintro z ⟨j, t, eq, r⟩
    obtain ⟨rfl, rfl⟩ := pair_eq.mp eq
    exact unique z r
  · intro y
    obtain ⟨i, name⟩ := e.onto y
    obtain ⟨s, A, u, m⟩ := (f.exact_union i y).mp name
    exact ⟨_, productObj_iff.mpr ⟨i, s, rfl, e.domain _ _ name, f.domain _ _ _ u⟩,
      i, s, rfl, .inr ⟨A, u, .inl m⟩⟩

theorem diagonal_not_strict_positive (hc : sigmaOneCof β < β) :
    ¬ StrictPredicate Mem (positive (diagonal h)) := by
  intro s
  obtain ⟨B, L, n, total, onto⟩ := native_listing_on_set h hc
  let Q := fun x y => SectionOfCode h x (triple x (ops h).empty y)
  let R := fun x b => ∃ y, L b y ∧ Q x y
  have nr : Native2 Mem R := by
    have t := @Term.coord (Obj β) 2
    have q := simple_triple_of_terms (t 0).lift (.param (ops h).empty) .last
    have app := (FixedPoint.native h (universalTable_spec h)).on_simple (t 0).lift.simple q
    exact ((n.apply (t 1).lift .last).conj app).ex
  obtain ⟨k, e⟩ := diagonal_tag h nr.pack_pairs
  let P := fun x => tagSupport k (tagSupport x B)
  have spec (x : Obj β) : positive (diagonal h) (P x) ↔ ∀ y, Q x y := by
    constructor
    · intro yes y
      obtain ⟨b, m, v⟩ := onto y
      have mem : Mem (pair k (pair x b)) (P x) :=
        mem_tagSupport.mpr ⟨_, mem_tagSupport.mpr ⟨b, m, rfl⟩, rfl⟩
      obtain ⟨a, d, eq, z, w, r⟩ := (e _).mpr (yes _ mem)
      obtain ⟨rfl, rfl⟩ := pair_eq.mp eq
      exact (total b m).unique w v ▸ r
    · intro all z m
      obtain ⟨u, g, rfl⟩ := mem_tagSupport.mp m
      obtain ⟨b, v, rfl⟩ := mem_tagSupport.mp g
      obtain ⟨y, w, _⟩ := total b v
      exact (e _).mp ⟨x, b, rfl, y, w, all y⟩
  have t : StrictGraph Mem (fun x _ => ∀ y, Q x y) := by
    have x := @Term.coord (Obj β) 2 0
    have p := simple_tagSupport k (simple_binary tagCode x.simple (Term.param B).simple)
    refine (SigmaTwo.subst_simple s (f := fun w : Fin 2 → Obj β => ![P (w 0)]) ?_).congr
      (fun w => spec (w 0))
    rintro _ ⟨i, rfl⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact p
  obtain ⟨j, code⟩ := (strictGraph_iff_code h).mp t
  have diag : (∀ y, Q j y) ↔ ∃ y, ¬ Q j y := code j (ops h).empty
  have pos : ∀ y, Q j y := by
    intro y
    by_contra no
    exact no (diag.mpr ⟨y, no⟩ y)
  obtain ⟨y, no⟩ := diag.mp pos
  exact no (pos y)

theorem weak_diagonal_nonzero (wk : Weak Mem (diagonal h) D) :
    ¬ Strong Mem D (fun _ => False) := by
  intro zero
  obtain ⟨E, n, spec⟩ := wk.2
  have test := (strong_empty_iff h).mp zero
  have x := (@Term.coord (Obj β) 1 0).lift.lift
  have U := (Term.last (v := coords (α := Obj β) 1)).lift
  apply diagonal_nonrecursive h
  exact ((n.apply x U .last).conj (test.apply U .last)).ex.ex.congr
    (fun w => (spec (w 0)).symm)

/-- If the Σ₁-cofinality is below β, a recursive set of intermediate strong
degree weakly computes the universal diagonal and strongly computes every
recursive set and every β-r.e. set with a β-r.e. positive support test. -/
theorem exists_half_jump (hc : sigmaOneCof β < β) :
    ∃ D, Native1 Mem D ∧ Native1 Mem (fun x => ¬ D x) ∧ Weak Mem (diagonal h) D ∧
      StrictlyBelow (fun _ => False) D ∧ StrictlyBelow D (diagonal h) ∧
      ∀ A, Native1 Mem A → (Native1 Mem (fun x => ¬ A x) ∨ Native1 Mem (positive A)) →
        Strong Mem A D := by
  obtain ⟨D, n, m, wk⟩ := recursive_weak_oracle h hc (diagonal_native h)
  refine ⟨D, n, m, wk, ⟨empty_le h, weak_diagonal_nonzero h wk⟩,
    ⟨diagonal_complete h n, ?_⟩, fun A a r => ?_⟩
  · exact fun bad => diagonal_not_strict_positive h hc
      ((strong_iff_strict_positive h n m wk (diagonal_native h)).mp bad)
  · exact (strong_iff_strict_positive h n m wk a).mpr
      (r.elim strict_positive (fun g => SigmaOne.strict g))

end OrdinalRecursion.Splitting
