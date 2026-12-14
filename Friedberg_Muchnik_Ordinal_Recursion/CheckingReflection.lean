module

public import Friedberg_Muchnik_Ordinal_Recursion.CheckingCertificate
public import Friedberg_Muchnik_Ordinal_Recursion.PairCarrier

namespace OrdinalRecursion

@[expose] public section

open Order Ordinal ZFSet MatrixTest Hull

universe u

variable {β : Ordinal.{u}} {H : Set (Obj β)} {n : ℕ}

def OutsideClosed (h : IsSuccLimit β) (H : Set (Obj β)) : Prop :=
  ∀ d ∈ H, (∃ y, ¬ sectionOfCode h d y) → ∃ y ∈ H, ¬ sectionOfCode h d y

theorem BasisClosed.descriptor (h : IsSuccLimit β) (b : BasisClosed H) (ne : H.Nonempty)
    (e : RudExpr (n + 3)) (a : Fin n → H) (x : H) :
    ∃ d ∈ H, ∀ y, sectionOfCode h d y ↔ holds e (fun i => (a i).val) x.val y := by
  let flag : RudExpr (n + 3) := .sing (.diff (.var 0) (.var 0))
  let t := RudExpr.bUnion e flag.lift
  have ht (v : Fin (n + 3) → ZFSet.{u}) :
      (∅ : ZFSet) ∈ t.eval v ↔ e.eval v ≠ ∅ := by
    have hf : flag.eval v = ({∅} : ZFSet) := by
      simp only [flag, RudExpr.eval_sing, singleton_inj, RudExpr.eval]
      ext
      simp
    simp only [t, RudExpr.mem_eval_bUnion, RudExpr.eval_lift, hf,
      mem_singleton, and_true, ne_eq, eq_empty, not_forall, not_not]
  let input := fun w : Eval.Input β => args (w 4) x.val (w 1) (fun i => (a i).val)
  have ct : Eval.CompiledIn h H (fun w => (t.evalObj (input w)).val) := by
    apply FamilyBasis.complete (A := Eval.CompiledIn h H) (Eval.compiledIn_binary h b ne)
      t (a := fun w i => (input w i).val)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨Eval.var h 4, b.pair_mem (b.tag_mem ne h _) (b.tag_mem ne h _),
        fun w => ⟨w 4, rfl, Eval.evaluates_var h w 4⟩⟩
    refine Fin.cases ?_ (fun k => ?_) j
    · exact ⟨Eval.literal h x.val, b.pair_mem (b.tag_mem ne h _) x.property,
        fun w => ⟨x.val, rfl, Eval.evaluates_literal h w x.val⟩⟩
    refine Fin.cases ?_ (fun m => ?_) k
    · exact ⟨Eval.var h 1, b.pair_mem (b.tag_mem ne h _) (b.tag_mem ne h _),
        fun w => ⟨w 1, rfl, Eval.evaluates_var h w 1⟩⟩
    · exact ⟨Eval.literal h (a m).val, b.pair_mem (b.tag_mem ne h _) (a m).property,
        fun w => ⟨(a m).val, rfl, Eval.evaluates_literal h w (a m).val⟩⟩
  obtain ⟨k, hk, ek⟩ := ct
  refine ⟨Eval.pair k (ops h).empty, b.pair_mem hk (b.empty_mem ne h), fun y => ?_⟩
  rw [sectionOfCode, FixedPoint.section_pair]
  unfold universalTable holds
  apply exists_congr
  intro z
  obtain ⟨v, hv, he⟩ := ek ![(ops h).empty, y, (ops h).empty, (ops h).empty, z]
  have hm : Mem (ops h).empty v ↔
      (e.evalObj (args z x.val y (fun i => (a i).val))).val ≠ ∅ := by
    change (∅ : ZFSet) ∈ v.val ↔ _
    rw [hv]
    exact ht _
  constructor
  · rintro ⟨u, hu, m⟩
    exact hm.mp ((he u).mp hu ▸ m)
  · exact fun m => ⟨v, (he v).mpr rfl, hm.mpr m⟩

theorem OutsideClosed.reflect (h : IsSuccLimit β) (s : OutsideClosed h H)
    (b : BasisClosed H) (ne : H.Nonempty) (e : RudExpr (n+3)) (a : Fin n → H) (x : H)
    (q : ∃ y, ¬ holds e (fun i => (a i).val) x.val y) :
    ∃ y : H, ¬ holds e (fun i => (a i).val) x.val y.val := by
  obtain ⟨d, hd, t⟩ := b.descriptor h ne e a x
  obtain ⟨y, hy⟩ := q
  obtain ⟨z, hz, u⟩ := s d hd ⟨y, mt (t y).mp hy⟩
  exact ⟨⟨z, hz⟩, mt (t z).mpr u⟩

theorem Hull.of_outside (h : IsSuccLimit β) (ne : H.Nonempty) (b : BasisClosed H)
    (s : OutsideClosed h H) : Hull H := by
  refine ⟨ne, b, ?_⟩
  intro n e a ha q
  let t : RudExpr (n+3) := .comp e (Fin.cons (.var 2) (fun i => .var i.succ.succ.succ))
  let g : RudExpr (n+3) := .ifEmpty t (.sing (.var 0))
  obtain ⟨x, hx⟩ := ne
  have test (y : Obj β) : ¬ holds g a x y ↔ (e.evalObj (Fin.cons y a)).val ≠ ∅ := by
    have eq (z : Obj β) :
        (g.evalObj (args z x y a)).val ≠ ∅ ↔ (e.evalObj (Fin.cons y a)).val = ∅ := by
      rw [RudExpr.evalObj, RudExpr.eval_ifEmpty_ne, and_iff_left (RudExpr.eval_sing_ne _ _)]
      have he : (fun i => (Fin.cons (α := fun _ => RudExpr (n+3)) (RudExpr.var 2)
          (fun i : Fin n => RudExpr.var i.succ.succ.succ) i).eval
            (fun j => (args z x y a j).val)) = fun i => (Fin.cons (α := fun _ => Obj β) y a i).val := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change e.eval _ = ∅ ↔ e.eval _ = ∅
      rw [he]
    constructor
    · exact fun no he => no ⟨x, (eq x).mpr he⟩
    · rintro u ⟨z, v⟩
      exact u ((eq z).mp v)
  obtain ⟨y, hy⟩ := q
  obtain ⟨z, hz⟩ := s.reflect h b ⟨x, hx⟩ g (fun i => ⟨a i, ha i⟩) ⟨x, hx⟩
    ⟨y, (test y).mpr hy⟩
  exact ⟨z.val, z.property, (test z.val).mp hz⟩

namespace MatrixTest

def succeeds (e : RudExpr (n + 3)) (a : Fin n → Obj β) (x : Obj β) : Prop :=
  ∃ y, ¬ holds e a x y

theorem succeeds_transfer (h : IsSuccLimit β) (hd : Hull H) (s : OutsideClosed h H)
    (e : RudExpr (n + 3)) (a : Fin n → H) (x : H) :
    succeeds e (fun i => (a i).val) x.val ↔
      ∃ y : H, ¬ holds e (fun i => (a i).val) x.val y.val :=
  ⟨s.reflect h hd.basis hd.nonempty e a x, fun ⟨y, hy⟩ => ⟨y.val, hy⟩⟩

theorem succeeds_iff (h : IsSuccLimit β) (hd : Hull H) (s : OutsideClosed h H)
    (e : RudExpr (n + 3)) (a : Fin n → H) (x : H)
    (f : H → Obj β) (v : ∀ w, (f w).val = collapse w) (sur : Function.Surjective f) :
    succeeds e (fun i => (a i).val) x.val ↔ succeeds e (fun i => f (a i)) (f x) := by
  rw [succeeds_transfer h hd s e a x]
  constructor
  · rintro ⟨y, no⟩
    exact ⟨f y, mt (collapse_iff hd e a x y f v sur).mpr no⟩
  · rintro ⟨z, no⟩
    obtain ⟨y, rfl⟩ := sur z
    exact ⟨y, mt (collapse_iff hd e a x y f v sur).mp no⟩

end MatrixTest
end
end OrdinalRecursion
