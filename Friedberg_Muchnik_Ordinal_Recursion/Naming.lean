module

public import Friedberg_Muchnik_Ordinal_Recursion.StageListing
public import Friedberg_Muchnik_Ordinal_Recursion.PairPrefix

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet Pairing

universe u
variable {β μ η : Ordinal.{u}}

def ClosedPairs (μ : Ordinal.{u}) : Prop :=
  ∀ a b, a < μ → b < μ → code a b < μ

noncomputable def pairingCodes (h : IsSuccLimit β) (l : IsSuccLimit μ)
    (b : μ ≤ β) (cl : ClosedPairs μ) : OrdinalCodes β μ where
  bound := b
  limit := l
  split := decode
  native := native_decode h
  unique := by
    rintro k a d x y ⟨i, _, e, ha, hd⟩ ⟨j, _, g, hx, hy⟩
    have ij := toZFSet_injective (e.trans g.symm)
    subst j
    exact ⟨Subtype.ext (ha.symm.trans hx), Subtype.ext (hd.symm.trans hy)⟩
  first := by
    rintro k a d small ⟨i, _, e, t, _⟩
    have hi : i < μ := toZFSet_mem_toZFSet_iff.1
      (show i.toZFSet ∈ μ.toZFSet from e.symm ▸ small)
    exact mem_toZFSet_iff.2 ⟨_, (fst_le i).trans_lt hi, t⟩
  pack := by
    intro x y hx hy
    obtain ⟨i, hi, rfl⟩ := (cut_iff h b x).1 hx
    obtain ⟨j, hj, rfl⟩ := (cut_iff h b y).1 hy
    have small := cl i j hi hj
    refine ⟨point h (small.trans_le b), (cut_point h _).2 small,
      (decode_point h _ _ _).2 rfl, ?_, ?_, ?_⟩
    · exact fun _ e => toZFSet_subset_toZFSet_iff.2 (left_le i j) e
    · exact fun _ e => toZFSet_subset_toZFSet_iff.2 (right_le i j) e
    · intro ne
      have jpos : 0 < j := lt_of_le_of_ne zero_le fun eq => ne (by
        change j.toZFSet = ∅
        rw [← eq, toZFSet_zero])
      exact (point_mem h _ _).2 ((left_le i 0).trans_lt (code_strictMono_right i jpos))

theorem ClosedPairs.above (cl : ClosedPairs β) (w : ω < β) {a : Ordinal.{u}} (ha : a < β) :
    ∃ η < β, IsSuccLimit η ∧ a < η := by
  have bound (n : ℕ) : a + n ≤ code a n := by
    induction n with
    | zero => simpa only [Nat.cast_zero, add_zero] using left_le a 0
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, ← succ_eq_add_one, succ_le_iff]
      exact ih.trans_lt (code_strictMono_right a (lt_succ _))
  have lo : a + ω ≤ code a ω := by
    apply (Ordinal.add_le_iff omega0_ne_zero).2
    intro i hi
    obtain ⟨n, rfl⟩ := lt_omega0.1 hi
    exact (bound n).trans_lt (code_strictMono_right a hi)
  exact ⟨a + ω, lo.trans_lt (cl a ω ha w), isSuccLimit_add a isSuccLimit_omega0,
    by simpa only [add_zero] using (add_lt_add_right omega0_pos a)⟩

theorem BasisClosed.pair {H : Set (Obj β)} (b : BasisClosed H) {x y : Obj β}
    (hx : x ∈ H) (hy : y ∈ H) : Eval.pair x y ∈ H := by
  have eq : (RudExpr.orderedPair (.var 0) (.var 1)).evalObj ![x, y] = Eval.pair x y := by
    apply Subtype.ext
    simp only [RudExpr.evalObj, RudExpr.eval_orderedPair, RudExpr.eval]
    rfl
  rw [← eq]
  apply b.eval
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hx
  · exact Fin.cases hy (fun i => Fin.elim0 i) j

def Uniformization (β : Ordinal.{u}) : Prop :=
  ∀ R : Obj β → Obj β → Prop, Native2 Mem R →
    ∃ F : Obj β → Obj β → Prop, Native2 Mem F ∧ (∀ x y, F x y → R x y) ∧
      ∀ x, (∃ y, R x y) → ∃! y, F x y

theorem projectum_le_of_listing (h : IsSuccLimit β) (u : Uniformization β)
    (b : μ ≤ β) {E : Obj β → Obj β → Prop} (n : Native2 Mem E)
    (d : ∀ k x, E k x → Cut μ k) (s : ∀ k x y, E k x → E k y → x = y)
    (all : ∀ i (hi : i < β), ∃ k, E k (point h hi)) : projectum β ≤ μ := by
  let R := fun x k => Cut β x ∧ E k x
  have r : Native2 Mem R :=
    (SigmaOne.matrix (Bounded.cut h le_rfl (.coord 0))).conj (n.apply (.coord 1) (.coord 0))
  obtain ⟨F, nf, sub, tot⟩ := u R r
  have unique (x : Obj β) (cx : Cut β x) : ∃! k, F x k := by
    obtain ⟨i, hi, rfl⟩ := (cut_iff h le_rfl x).1 cx
    obtain ⟨k, ek⟩ := all i hi
    exact tot _ ⟨k, cx, ek⟩
  have value (i : Ordinal.{u}) (hi : i < β) :
      ∃ j : Ordinal.{u}, ∃ hj : j < μ, F (point h hi) (point h (hj.trans_le b)) := by
    obtain ⟨k, ek, _⟩ := unique _ ((cut_point h hi).2 hi)
    obtain ⟨j, hj, rfl⟩ := (cut_iff h b k).1 (d k _ (sub _ _ ek).2)
    exact ⟨j, hj, ek⟩
  let f := fun i : Ordinal.{u} => if hi : i < β then (value i hi).choose else 0
  have spec (i) (hi : i < β) :
      ∃ hj : f i < μ, F (point h hi) (point h (hj.trans_le b)) := by
    unfold f
    simp only [dite_eq_left hi]
    exact (value i hi).choose_spec
  apply projectum_min
  refine ⟨f, ⟨le_rfl, b, fun i hi => (spec i hi).choose, ?_⟩, ?_⟩
  · refine SigmaOne.congr nf ?_
    intro w
    constructor
    · intro e
      obtain ⟨i, hi, x⟩ := (cut_iff h le_rfl _).1 (sub _ _ e).1
      obtain ⟨hj, ek⟩ := spec i hi
      rw [← x] at ek
      exact ⟨i, hi, congrArg Subtype.val x.symm,
        congrArg Subtype.val ((unique _ (sub _ _ e).1).unique ek e)⟩
    · rintro ⟨i, hi, e, g⟩
      obtain ⟨hj, ek⟩ := spec i hi
      have a : w 0 = point h hi := Subtype.ext e.symm
      have t : w 1 = point h (hj.trans_le b) := Subtype.ext g.symm
      rw [a, t]
      exact ek
  · intro i hi j hj e
    obtain ⟨a, e₁⟩ := spec i hi
    obtain ⟨t, e₂⟩ := spec j hj
    have key := (point_eq h (a.trans_le b) (t.trans_le b)).2 e
    rw [← key] at e₂
    exact (point_eq h hi hj).1 (s _ _ _ (sub _ _ e₁).2 (sub _ _ e₂).2)

end OrdinalRecursion
