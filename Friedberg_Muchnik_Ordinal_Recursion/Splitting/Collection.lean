module

public import Friedberg_Muchnik_Ordinal_Recursion.Definability.Strict
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.Restriction

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order ZFSet

universe u

variable {β : Ordinal.{u}} {D U : Obj β} {E : Obj β → Obj β → Prop}

namespace LocalCollection

def Collects (D : Obj β) : Prop :=
  ∀ E, Native2 Mem E → (∀ x, Mem x D → ∃ y, E x y) →
    ∃ B, ∀ x, Mem x D → ∃ y, Mem y B ∧ E x y

theorem Collects.subset (c : Collects D) (s : ∀ x, Mem x U → Mem x D) : Collects U := by
  intro E n t
  let _ : Nonempty (Obj β) := ⟨D⟩
  let F := fun x y => E x y ∨ ¬ Mem x U
  have f : Native2 Mem F := SigmaOne.disj n (.matrix (.neg (.mem (.coord 0) (.param U))))
  obtain ⟨B, b⟩ := c F f (fun x _ => by
    by_cases hx : Mem x U
    · obtain ⟨y, hy⟩ := t x hx
      exact ⟨y, .inl hy⟩
    · exact ⟨U, .inr hx⟩)
  refine ⟨B, fun x hx => ?_⟩
  obtain ⟨y, hy, ok⟩ := b x (s x hx)
  exact ⟨y, hy, ok.resolve_right (not_not.mpr hx)⟩

theorem Collects.rows (c : Collects D) {p : Obj β → Obj β → Obj β → Prop}
    (b : Matrix3 p) (t : ∀ x, Mem x D → ∃ y w, p x y w) :
    ∃ B, ∀ x, Mem x D → RowIn p x B := by
  have m : Native2 Mem (RowIn p) := by
    have x := @Term.coord (Obj β) 2 0
    have B := @Term.coord (Obj β) 2 1
    have y := Term.last (v := coords (α := Obj β) 2)
    exact .matrix (B.simple.bex (B.lift.simple.bex (b.apply x.lift.lift y.lift .last)))
  obtain ⟨A, a⟩ := c _ m (fun x hx => by
    obtain ⟨y, w, ok⟩ := t x hx
    let T : Obj β := ⟨{y.val, w.val}, (S_rudClosed β).upair y.property w.property⟩
    exact ⟨T, y, mem_pair.2 (.inl rfl), w, mem_pair.2 (.inr rfl), ok⟩)
  refine ⟨⟨⋃₀ A.val, (S_rudClosed β).sUnion A.property⟩, fun x hx => ?_⟩
  obtain ⟨T, ht, y, hy, w, hw, ok⟩ := a x hx
  exact ⟨y, mem_sUnion.2 ⟨T.val, ht, hy⟩, w, mem_sUnion.2 ⟨T.val, ht, hw⟩, ok⟩

theorem Collects.indexed (h : IsSuccLimit β) (c : Collects D) (F : Obj β → Obj β)
    (s : Simple (coords 2) (fun w => F (w 0)))
    (cs : ∀ x, Mem x D → Collects (F x))
    (spec : ∀ z, Mem z U ↔ ∃ x, Mem x D ∧ Mem z (F x)) : Collects U := by
  intro E n t
  obtain ⟨p, b, e⟩ := n.matrix3 h
  let R := fun x B => ∀ z, Mem z (F x) → RowIn p z B
  have m : Native2 Mem R := by
    have B := @Term.coord (Obj β) 2 1
    have z := Term.last (v := coords (α := Obj β) 2)
    have y := Term.last (v := Bind (coords (α := Obj β) 2))
    exact .matrix (s.ball (B.lift.simple.bex (B.lift.lift.simple.bex
      (b.apply z.lift.lift y.lift .last))))
  obtain ⟨A, a⟩ := c R m (fun x hx => (cs x hx).rows b (fun z hz => by
    obtain ⟨y, hy⟩ := t z ((spec z).2 ⟨x, hx, hz⟩)
    exact ⟨y, (e z y).1 hy⟩))
  refine ⟨⟨⋃₀ A.val, (S_rudClosed β).sUnion A.property⟩, fun z hz => ?_⟩
  obtain ⟨x, hx, m⟩ := (spec z).1 hz
  obtain ⟨B, hb, r⟩ := a x hx
  obtain ⟨y, hy, w, _, ok⟩ := r z m
  exact ⟨y, mem_sUnion.2 ⟨B.val, hb, hy⟩, (e z y).2 ⟨w, ok⟩⟩

inductive Hereditary : Obj β → Prop where
  | intro (D : Obj β) (c : Collects D) (m : ∀ x, Mem x D → Hereditary x) : Hereditary D

theorem Hereditary.collects (g : Hereditary D) : Collects D := by
  cases g with | intro _ c _ => exact c

theorem Hereditary.member (g : Hereditary D) : ∀ x, Mem x D → Hereditary x := by
  cases g with | intro _ _ m => exact m

theorem Hereditary.rud (h : IsSuccLimit β) {n : ℕ} (e : RudExpr n) {a : Fin n → Obj β}
    (g : ∀ i, Hereditary (a i)) : Hereditary (e.evalObj a) := by
  induction e with
  | var i => exact g i
  | upair r t hr ht =>
    constructor
    · intro E _ tot
      obtain ⟨x, hx⟩ := tot _ (RudExpr.mem_evalObj_upair.2 (.inl rfl))
      obtain ⟨y, hy⟩ := tot _ (RudExpr.mem_evalObj_upair.2 (.inr rfl))
      refine ⟨⟨{x.val, y.val}, (S_rudClosed β).upair x.property y.property⟩, fun z hz => ?_⟩
      rcases RudExpr.mem_evalObj_upair.1 hz with rfl | rfl
      · exact ⟨x, mem_pair.2 (.inl rfl), hx⟩
      · exact ⟨y, mem_pair.2 (.inr rfl), hy⟩
    · intro z hz
      rcases RudExpr.mem_evalObj_upair.1 hz with rfl | rfl
      · exact hr g
      · exact ht g
  | diff r t hr _ =>
    exact .intro _ ((hr g).collects.subset fun _ hx => (RudExpr.mem_evalObj_diff.1 hx).1)
      fun _ hx => (hr g).member _ (RudExpr.mem_evalObj_diff.1 hx).1
  | comp r args hr ha => exact hr (a := fun i => (args i).evalObj a) (fun i => ha i g)
  | @bUnion n r t hr ht =>
    let F := fun x => t.evalObj (Fin.cons x a)
    have good (x) (hx : Mem x (r.evalObj a)) : Hereditary (F x) := by
      apply ht
      intro i
      cases i using Fin.cases with
      | zero => exact (hr g).member _ hx
      | succ i => exact g i
    have s : Simple (coords 2) (fun w => F (w 0)) := by
      apply t.simple (a := fun w : Fin 2 → Obj β => Fin.cons (w 0) a)
      intro i
      cases i using Fin.cases with
      | zero => exact (Term.coord 0).simple
      | succ i => exact (Term.param (a i)).simple
    refine .intro _ ((hr g).collects.indexed h F s (fun x hx => (good x hx).collects)
      (fun _ => RudExpr.mem_evalObj_bUnion)) ?_
    intro z hz
    obtain ⟨x, hx, hz⟩ := RudExpr.mem_evalObj_bUnion.1 hz
    exact (good x hx).member _ hz

theorem hereditary_fine (h : IsSuccLimit β) (hc : sigmaOneCof β = β) {ν : Ordinal.{u}}
    (b : ν < β) : Hereditary (fine h b) := by
  induction ν using Ordinal.limitRecOn with
  | zero =>
    have no (x : Obj β) (hx : Mem x (fine h b)) : False := by
      change x.val ∈ C 0 at hx
      rw [C_zero] at hx
      exact notMem_empty _ hx
    exact .intro _ (fun _ _ _ => ⟨(ops h).empty, fun x hx => (no x hx).elim⟩)
      (fun x hx => (no x hx).elim)
  | add_one ν ih =>
    have a : ν < β := (lt_succ ν).trans b
    have eq : fine h b = CPlusCode.{u}.evalObj ![fine h a] := by
      apply Subtype.ext
      change C (ν + 1) = CPlusCode.{u}.eval _
      rw [C_succ]
      change CPlusCode.{u}.eval ![C ν] = _
      congr 1
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    rw [eq]
    apply Hereditary.rud h
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact ih a
  | limit ν l ih =>
    let G : Obj β := ⟨stageHistory ν, stageHistory_mem_S h b⟩
    let F := CollectionProof.readRow G
    have eq (i) (a : i < ν) : F (point h (a.trans b)) = fine h (a.trans b) :=
      CollectionProof.readRow_eq h b a.le rfl
    have good (x : Obj β) (hx : Mem x (point h b)) : Hereditary (F x) := by
      obtain ⟨i, a, rfl⟩ := (cut_iff h b.le x).1 hx
      rw [eq i a]
      exact ih i a _
    have spec (z) : Mem z (fine h b) ↔ ∃ x, Mem x (point h b) ∧ Mem z (F x) := by
      change z.val ∈ C ν ↔ _
      rw [C_limit l, mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨point h (i.property.trans b), (point_mem h _ _).2 i.property, ?_⟩
        rw [eq i i.property]
        exact hi
      · rintro ⟨x, hx, hz⟩
        obtain ⟨i, a, rfl⟩ := (cut_iff h b.le x).1 hx
        rw [eq i a] at hz
        exact ⟨⟨i, a⟩, hz⟩
    have d : Collects (point h b) :=
      fun _ n t => proper_native_collection h (b.trans_eq hc.symm) n t
    have s : Simple (coords 2) (fun w => F (w 0)) :=
      Eval.simple_binary StageCheck.rowCode (Term.param G).simple (Term.coord 0).simple
    refine .intro _ (d.indexed h F s (fun x hx => (good x hx).collects) spec) ?_
    intro z hz
    obtain ⟨x, hx, hz⟩ := (spec z).1 hz
    exact (good x hx).member _ hz

end LocalCollection

open LocalCollection

theorem collection_iff (h : IsSuccLimit β) : Collection β ↔ sigmaOneCof β = β := by
  refine ⟨sigmaOneCof_eq_of_collection h, ?_⟩
  intro hc E n D
  obtain ⟨_, b, m⟩ := mem_fine h D
  exact ((hereditary_fine h hc b).member D m).collects E n

theorem bounded_forall_on (h : IsSuccLimit β)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {D : Γ → Obj β} {p : Γ × Obj β → Prop}
    {L : Γ → Prop} (l : SigmaOne Mem v L) (hc : ∀ w, L w → LocalCollection.Collects (D w))
    (d : Term v D) (n : SigmaOne Mem (Bind v) p) :
    SigmaOne Mem v (fun w => L w ∧ ∀ x, Mem x (D w) → p (w, x)) := by
  obtain ⟨q, b, e⟩ := n.packed h
  have s : Subst v (Bind v) Prod.fst := fun a => .var (.prev a)
  have a := b.subst (Subst.bind (Subst.bind s))
  have m := (SigmaOne.matrix (.ball d.lift ((Term.last (v := v)).lift.simple.bex a))).ex
  refine (l.conj m).congr ?_
  intro w
  refine and_congr_right fun lw => ?_
  constructor
  · rintro ⟨B, t⟩ x hx
    obtain ⟨y, _, hy⟩ := t x hx
    exact (e (w, x)).2 ⟨y, hy⟩
  · intro t
    let R := fun x y => q ((w, x), y)
    have r : Native2 Mem R := by
      refine .matrix (b.subst (f := fun z : Fin 2 → Obj β => ((w, z 0), z 1)) ?_)
      intro _ ht
      cases ht with
      | last => exact .coord 1
      | prev a =>
        cases a with
        | last => exact .coord 0
        | @prev x a => exact .param (x w)
    exact hc w lw _ r (fun x hx => (e (w, x)).1 (t x hx))

theorem bounded_forall (h : IsSuccLimit β) (hc : Collection β)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {D : Γ → Obj β} {p : Γ × Obj β → Prop}
    (d : Term v D) (n : SigmaOne Mem (Bind v) p) :
    SigmaOne Mem v (fun w => ∀ x, Mem x (D w) → p (w, x)) := by
  have l := SigmaOne.matrix (Bounded.eq (R := Mem) d d)
  exact (bounded_forall_on h l (fun w _ E a => hc E a (D w)) d n).congr
    (fun _ => and_iff_right rfl)

theorem native_positive (h : IsSuccLimit β) (hc : Collection β) {A : Obj β → Prop}
    (n : Native1 Mem A) : Native1 Mem (fun P => ∀ x, Mem x P → A x) :=
  bounded_forall h hc (.coord 0) (n.apply .last)

end OrdinalRecursion.Splitting
