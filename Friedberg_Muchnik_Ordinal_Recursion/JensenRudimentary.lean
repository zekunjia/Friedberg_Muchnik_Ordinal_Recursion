module

public import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

namespace OrdinalRecursion

@[expose] public section

universe u v

open ZFSet

inductive RudExpr : ℕ → Type
  | var {n : ℕ} (i : Fin n) : RudExpr n
  | upair {n : ℕ} (a b : RudExpr n) : RudExpr n
  | diff {n : ℕ} (a b : RudExpr n) : RudExpr n
  | comp {m n : ℕ} (f : RudExpr m) (args : Fin m → RudExpr n) : RudExpr n
  | bUnion {n : ℕ} (a : RudExpr n) (g : RudExpr (n + 1)) : RudExpr n

namespace RudExpr

variable {n : ℕ}

noncomputable def eval : {n : ℕ} → RudExpr n → (Fin n → ZFSet.{u}) → ZFSet.{u}
  | _, .var i, v => v i
  | _, .upair a b, v => {a.eval v, b.eval v}
  | _, .diff a b, v => a.eval v \ b.eval v
  | _, .comp f args, v => f.eval fun i => (args i).eval v
  | _, .bUnion a g, v => ⋃ z : a.eval v, g.eval (Fin.cons z.val v)

theorem mem_eval_bUnion {a : RudExpr n} {g : RudExpr (n + 1)}
    {v : Fin n → ZFSet.{u}} {x : ZFSet.{u}} :
    x ∈ (bUnion a g).eval v ↔ ∃ z ∈ a.eval v, x ∈ g.eval (Fin.cons z v) := by
  rw [eval, mem_iUnion]
  exact ⟨fun ⟨z, h⟩ => ⟨z.val, z.property, h⟩, fun ⟨z, hz, h⟩ => ⟨⟨z, hz⟩, h⟩⟩

theorem hasVar (e : RudExpr n) : Nonempty (Fin n) := by
  induction e with
  | var i => exact ⟨i⟩
  | upair _ _ h _ | diff _ _ h _ | bUnion _ _ h _ => exact h
  | comp _ _ h k => exact h.elim k

def union₀ (a : RudExpr n) : RudExpr n := bUnion a (.var 0)

def sing (a : RudExpr n) : RudExpr n := upair a a

def orderedPair (a b : RudExpr n) : RudExpr n := upair (sing a) (upair a b)

@[simp] theorem eval_union₀ (a : RudExpr n) (v : Fin n → ZFSet.{u}) :
    a.union₀.eval v = ⋃₀ (a.eval v) := by
  ext x
  simp [union₀, eval]

@[simp] theorem eval_sing (a : RudExpr n) (v : Fin n → ZFSet.{u}) :
    a.sing.eval v = {a.eval v} := by
  rw [sing, eval, pair_eq_singleton]

@[simp] theorem eval_orderedPair (a b : RudExpr n) (v : Fin n → ZFSet.{u}) :
    (a.orderedPair b).eval v = ZFSet.pair (a.eval v) (b.eval v) := by
  rw [orderedPair, eval, eval_sing, eval, ZFSet.pair]

end RudExpr

def RudClosed (T : ZFSet.{u}) : Prop :=
  ∀ ⦃n : ℕ⦄ (e : RudExpr n) (v : Fin n → ZFSet.{u}), (∀ i, v i ∈ T) → e.eval v ∈ T

variable {T R x y : ZFSet.{u}}

noncomputable def rudStep (T : ZFSet.{u}) : ZFSet.{u} :=
  ⋃ n : ℕ, ⋃ e : RudExpr n, ZFSet.range fun v : Fin n → T => e.eval fun i => (v i).val

theorem mem_rudStep :
    x ∈ rudStep T ↔ ∃ (n : ℕ) (e : RudExpr n) (v : Fin n → ZFSet.{u}),
      (∀ i, v i ∈ T) ∧ e.eval v = x := by
  simp only [rudStep, mem_iUnion, mem_range]
  constructor
  · rintro ⟨n, e, v, rfl⟩
    exact ⟨n, e, fun i => (v i).val, fun i => (v i).property, rfl⟩
  · rintro ⟨n, e, v, hv, rfl⟩
    exact ⟨n, e, fun i => ⟨v i, hv i⟩, rfl⟩

theorem subset_rudStep (T : ZFSet.{u}) : T ⊆ rudStep T := by
  intro x hx
  exact mem_rudStep.mpr ⟨1, .var 0, fun _ => x, fun _ => hx, rfl⟩

theorem rudStep_mono (h : T ⊆ R) : rudStep T ⊆ rudStep R := by
  intro x hx
  obtain ⟨n, e, v, hv, rfl⟩ := mem_rudStep.mp hx
  exact mem_rudStep.mpr ⟨n, e, v, fun i => h (hv i), rfl⟩

noncomputable def rudStage (T : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => T
  | n + 1 => rudStep (rudStage T n)

theorem rudStage_mono (T : ZFSet.{u}) : Monotone (rudStage T) :=
  monotone_nat_of_le_succ fun n => subset_rudStep (rudStage T n)

noncomputable def rudClosure (T : ZFSet.{u}) : ZFSet.{u} := ⋃ n : ℕ, rudStage T n

theorem subset_rudClosure (T : ZFSet.{u}) : T ⊆ rudClosure T :=
  subset_iUnion (rudStage T) 0

theorem common_stage {ι : Type v} [LinearOrder ι] [Nonempty ι] [Small.{u} ι]
    {F : ι → ZFSet.{u}} (h : Monotone F) {n : ℕ} {v : Fin n → ZFSet.{u}}
    (hv : ∀ i, v i ∈ ⋃ k, F k) : ∃ k, ∀ i, v i ∈ F k := by
  choose j hj using fun i => mem_iUnion.mp (hv i)
  obtain ⟨k, hk⟩ := (Set.finite_range j).bddAbove
  exact ⟨k, fun i => h (hk (Set.mem_range_self i)) (hj i)⟩

theorem rudClosed_rudClosure (T : ZFSet.{u}) : RudClosed (rudClosure T) := by
  intro n e v hv
  obtain ⟨k, hk⟩ := common_stage (rudStage_mono T) hv
  exact mem_iUnion.mpr ⟨k + 1, mem_rudStep.mpr ⟨n, e, v, hk, rfl⟩⟩

theorem rudClosure_induction {P : ZFSet.{u} → Prop} (hx : x ∈ rudClosure T)
    (base : ∀ y ∈ T, P y)
    (step : ∀ {n : ℕ} (e : RudExpr n) (v : Fin n → ZFSet.{u}),
      (∀ i, v i ∈ rudClosure T) → (∀ i, P (v i)) → P (e.eval v)) : P x := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  clear hx
  induction k generalizing x with
  | zero => exact base x hk
  | succ k ih =>
    obtain ⟨n, e, v, hv, rfl⟩ := mem_rudStep.mp hk
    exact step e v (fun i => mem_iUnion.mpr ⟨k, hv i⟩) (fun i => ih (hv i))

theorem rudClosure_minimal (h : T ⊆ R) (hr : RudClosed R) : rudClosure T ⊆ R := by
  intro x hx
  exact rudClosure_induction (P := (· ∈ R)) hx (fun _ hy => h hy) (fun e v _ => hr e v)

theorem rudClosure_mono (h : T ⊆ R) : rudClosure T ⊆ rudClosure R :=
  rudClosure_minimal (fun _ hx => subset_rudClosure R (h hx)) (rudClosed_rudClosure R)

theorem RudExpr.eval_hereditarily {n : ℕ} (e : RudExpr n) (h : RudClosed R)
    (v : Fin n → ZFSet.{u}) (hv : ∀ i, Hereditarily (· ∈ R) (v i)) :
    Hereditarily (· ∈ R) (e.eval v) := by
  induction e with
  | var i => exact hv i
  | upair a b ha hb =>
    refine hereditarily_iff.mpr ⟨h (.upair a b) v (fun i => (hv i).self), ?_⟩
    intro z hz
    rw [eval, mem_pair] at hz
    rcases hz with rfl | rfl
    · exact ha v hv
    · exact hb v hv
  | diff a b ha _ =>
    refine hereditarily_iff.mpr ⟨h (.diff a b) v (fun i => (hv i).self), ?_⟩
    intro z hz
    rw [eval, mem_sdiff] at hz
    exact (ha v hv).mem hz.1
  | comp f args hf hargs => exact hf _ (fun i => hargs i v hv)
  | bUnion a g ha hg =>
    refine hereditarily_iff.mpr ⟨h (.bUnion a g) v (fun i => (hv i).self), ?_⟩
    intro y hy
    obtain ⟨z, hz, hy⟩ := mem_eval_bUnion.mp hy
    refine (hg (Fin.cons z v) ?_).mem hy
    intro i
    cases i using Fin.cases with
    | zero => exact (ha v hv).mem hz
    | succ i => exact hv i

theorem rudClosure_transitive (ht : T.IsTransitive) : (rudClosure T).IsTransitive := by
  have base : ∀ x ∈ T, Hereditarily (· ∈ rudClosure T) x := by
    intro x
    induction x using ZFSet.inductionOn with
    | _ x ih =>
      intro hx
      exact hereditarily_iff.mpr ⟨subset_rudClosure T hx,
        fun y hy => ih y hy (ht.mem_trans hy hx)⟩
  intro x hx y hy
  have hx' := rudClosure_induction hx base
    (fun e v _ => e.eval_hereditarily (rudClosed_rudClosure T) v)
  exact (hx'.mem hy).self

namespace RudClosed

private theorem binary (h : RudClosed T) (e : RudExpr 2) (hx : x ∈ T) (hy : y ∈ T) :
    e.eval ![x, y] ∈ T := by
  apply h
  intro i
  cases i using Fin.cases with
  | zero => exact hx
  | succ i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hy

theorem upair (h : RudClosed T) (hx : x ∈ T) (hy : y ∈ T) : ({x, y} : ZFSet) ∈ T :=
  binary h (.upair (.var 0) (.var 1)) hx hy

theorem diff (h : RudClosed T) (hx : x ∈ T) (hy : y ∈ T) : x \ y ∈ T :=
  binary h (.diff (.var 0) (.var 1)) hx hy

theorem singleton (h : RudClosed T) (hx : x ∈ T) : ({x} : ZFSet) ∈ T := by
  rw [← pair_eq_singleton]
  exact h.upair hx hx

theorem pair (h : RudClosed T) (hx : x ∈ T) (hy : y ∈ T) : ZFSet.pair x y ∈ T :=
  h.upair (h.singleton hx) (h.upair hx hy)

theorem sUnion (h : RudClosed T) (hx : x ∈ T) : ⋃₀ x ∈ T := by
  have he := h (RudExpr.union₀ (.var (0 : Fin 1))) (fun _ => x) (fun _ => hx)
  rw [RudExpr.eval_union₀, RudExpr.eval] at he
  exact he

theorem union (h : RudClosed T) (hx : x ∈ T) (hy : y ∈ T) : x ∪ y ∈ T :=
  h.sUnion (h.upair hx hy)

theorem insert (h : RudClosed T) (hx : x ∈ T) (hy : y ∈ T) : insert x y ∈ T := by
  rw [insert_eq]
  exact h.union (h.singleton hx) hy

theorem prod (h : RudClosed T) (hx : x ∈ T) (hy : y ∈ T) : ZFSet.prod x y ∈ T := by
  let e : RudExpr 2 :=
    .bUnion (.var 0) (.bUnion (.var 2) (.sing (.orderedPair (.var 1) (.var 0))))
  have he : e.eval ![x, y] = ZFSet.prod x y := by
    ext z
    simp only [e, RudExpr.mem_eval_bUnion, RudExpr.eval_sing, RudExpr.eval_orderedPair,
      mem_singleton, mem_prod]
    rfl
  rw [← he]
  exact binary h e hx hy

end RudClosed

end

end OrdinalRecursion
