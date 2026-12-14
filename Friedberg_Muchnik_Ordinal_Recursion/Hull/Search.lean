module

public import Friedberg_Muchnik_Ordinal_Recursion.Eval.Diagonal
public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Basis

namespace OrdinalRecursion

@[expose] public section

universe u

open Order Ordinal ZFSet

variable {β : Ordinal.{u}} {H : Set (Obj β)}

namespace BasisClosed

theorem pair_mem (b : BasisClosed H) {x y : Obj β} (hx : x ∈ H) (hy : y ∈ H) :
    Eval.pair x y ∈ H := by
  let e : RudExpr 2 := .orderedPair (.var 0) (.var 1)
  have he : Eval.pair x y = e.evalObj ![x, y] := by
    apply Subtype.ext
    simp only [e, RudExpr.evalObj, RudExpr.eval_orderedPair, RudExpr.eval]
    rfl
  rw [he]
  apply b.eval
  intro i
  cases i using Fin.cases with
  | zero => exact hx
  | succ i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hy

theorem empty_mem (b : BasisClosed H) (ne : H.Nonempty) (h : IsSuccLimit β) :
    (ops h).empty ∈ H := by
  obtain ⟨x, hx⟩ := ne
  let e : RudExpr 1 := .diff (.var 0) (.var 0)
  have he : (ops h).empty = e.evalObj (fun _ => x) := by
    apply Subtype.ext
    change (∅ : ZFSet) = x.val \ x.val
    ext
    simp
  rw [he]
  exact b.eval _ (fun _ => hx)

theorem tag_mem (b : BasisClosed H) (ne : H.Nonempty) (h : IsSuccLimit β) (n : ℕ) :
    Eval.tag h n ∈ H := by
  induction n with
  | zero =>
    have he : Eval.tag h 0 = (ops h).empty := by
      apply Subtype.ext
      exact toZFSet_zero
    rw [he]
    exact b.empty_mem ne h
  | succ n ih =>
    let e : RudExpr 1 := .join (.sing (.var 0)) (.var 0)
    have he : Eval.tag h (n + 1) = e.evalObj (fun _ => Eval.tag h n) := by
      apply Subtype.ext
      change (↑(n + 1) : Ordinal).toZFSet = e.eval (fun _ => (n : Ordinal).toZFSet)
      rw [Nat.cast_succ, toZFSet_add_one, insert_eq, show e = _ from rfl]
      exact ((RudExpr.eval_join _ _ _).trans (by rw [RudExpr.eval_sing]; rfl)).symm
    rw [he]
    exact b.eval _ (fun _ => ih)

end BasisClosed

variable (h : IsSuccLimit β)

namespace Eval

def CompiledIn (H : Set (Obj β)) (f : Input β → ZFSet.{u}) : Prop :=
  ∃ e ∈ H, ∀ w, ∃ y : Obj β, y.val = f w ∧ ∀ z, Evaluates h w e z ↔ y = z

theorem compiledIn_binary (b : BasisClosed H) (ne : H.Nonempty)
    (j : Fin 7) (f g : Input β → ZFSet.{u})
    (p : CompiledIn h H f) (q : CompiledIn h H g) :
    CompiledIn h H (fun w => (FamilyBasis.basisExpr j).eval ![f w, g w]) := by
  obtain ⟨a, ha, ea⟩ := p
  obtain ⟨c, hc, ec⟩ := q
  refine ⟨node h j a c, b.pair_mem (b.tag_mem ne h _) (b.pair_mem ha hc), ?_⟩
  intro w
  obtain ⟨s, hs, ps⟩ := ea w
  obtain ⟨t, ht, pt⟩ := ec w
  refine ⟨op j s t, ?_, ?_⟩
  · have eq : (fun i => (![s, t] i).val) = ![f w, g w] := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hs
      · exact Fin.cases ht (fun i => Fin.elim0 i) i
    exact congrArg (FamilyBasis.basisExpr j).eval eq
  · intro y
    rw [evaluates_node]
    constructor
    · rintro ⟨s', t', val₁, val₂, eq⟩
      rw [(ps s').1 val₁, (pt t').1 val₂]
      exact eq
    · intro eq
      exact ⟨s, t, (ps s).2 rfl, (pt t).2 rfl, eq⟩

theorem compiledIn_test (b : BasisClosed H) (ne : H.Nonempty)
    {n : ℕ} (e : RudExpr (n + 1)) (a : Fin n → Obj β) (ha : ∀ i, a i ∈ H) :
    CompiledIn h H (fun w => (e.evalObj (Fin.cons (w 1) a)).val) := by
  let t : Input β → Fin (n + 1) → Obj β := fun w => Fin.cons (w 1) a
  apply FamilyBasis.complete (A := CompiledIn h H) (compiledIn_binary h b ne) e
    (a := fun w i => (t w i).val)
  intro i
  cases i using Fin.cases with
  | zero =>
    exact ⟨var h 1, b.pair_mem (b.tag_mem ne h _) (b.tag_mem ne h _),
      fun w => ⟨w 1, rfl, evaluates_var h w 1⟩⟩
  | succ i =>
    exact ⟨literal h (a i), b.pair_mem (b.tag_mem ne h _) (ha i),
      fun w => ⟨a i, rfl, evaluates_literal h w (a i)⟩⟩

end Eval

def SearchClosed (H : Set (Obj β)) : Prop :=
  ∀ e ∈ H, (∃ y, SectionOfCode h e y) → ∃ y ∈ H, SectionOfCode h e y

theorem Hull.of_search (ne : H.Nonempty) (b : BasisClosed H) (s : SearchClosed h H) :
    Hull H := by
  refine ⟨ne, b, ?_⟩
  intro n e a ha hex
  let flag : RudExpr (n + 1) := .sing (.diff (.var 0) (.var 0))
  let t := RudExpr.bUnion e flag.lift
  have ht (v : Fin (n + 1) → ZFSet.{u}) :
      (∅ : ZFSet) ∈ t.eval v ↔ e.eval v ≠ ∅ := by
    have hf : flag.eval v = ({∅} : ZFSet) := by
      rw [show flag = _ from rfl]
      simp only [flag, RudExpr.eval_sing, singleton_inj, RudExpr.eval]
      ext
      simp
    simp only [t, RudExpr.mem_eval_bUnion, RudExpr.eval_lift, hf,
      mem_singleton, and_true, ne_eq, eq_empty, not_forall, not_not]
  obtain ⟨k, hk, ek⟩ := Eval.compiledIn_test h b ne t a ha
  let z := Eval.pair k (ops h).empty
  have hz : z ∈ H := b.pair_mem hk (b.empty_mem ne h)
  have he (y : Obj β) : SectionOfCode h z y ↔ (e.evalObj (Fin.cons y a)).val ≠ ∅ := by
    rw [SectionOfCode, show z = Eval.pair k (ops h).empty from rfl, FixedPoint.section_pair]
    unfold universalTable
    have he' (w : Obj β) : (∃ v, Eval.Evaluates h
        ![(ops h).empty, y, (ops h).empty, (ops h).empty, w] k v ∧ Mem (ops h).empty v) ↔
        (e.evalObj (Fin.cons y a)).val ≠ ∅ := by
      obtain ⟨v, hv, hv'⟩ := ek ![(ops h).empty, y, (ops h).empty, (ops h).empty, w]
      change v.val = (t.evalObj (Fin.cons y a)).val at hv
      have hmem : Mem (ops h).empty v ↔ (e.evalObj (Fin.cons y a)).val ≠ ∅ := by
        change (∅ : ZFSet) ∈ v.val ↔ _
        rw [hv]
        exact ht _
      constructor
      · rintro ⟨v', ev, hmem'⟩
        exact hmem.mp ((hv' v').mp ev ▸ hmem')
      · exact fun hne => ⟨v, (hv' v).mpr rfl, hmem.mpr hne⟩
    exact ⟨fun ⟨w, hw⟩ => (he' w).mp hw, fun hy => ⟨(ops h).empty, (he' _).mpr hy⟩⟩
  obtain ⟨y, hy⟩ := hex
  obtain ⟨t, ht, ht'⟩ := s z hz ⟨y, (he y).mpr hy⟩
  exact ⟨t, ht, (he t).mp ht'⟩

end

end OrdinalRecursion
