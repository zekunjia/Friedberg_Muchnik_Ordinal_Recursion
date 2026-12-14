module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Rudimentary

namespace OrdinalRecursion

@[expose] public section

universe u

open ZFSet

namespace RudExpr

variable {m n : ℕ}

def join (a b : RudExpr n) : RudExpr n := union₀ (upair a b)

@[simp] theorem eval_join (a b : RudExpr n) (v : Fin n → ZFSet.{u}) :
    (a.join b).eval v = a.eval v ∪ b.eval v := by
  rw [join, eval_union₀, eval, sUnion_pair]

def lift (e : RudExpr n) : RudExpr (n + 1) := comp e fun i => .var i.succ

@[simp] theorem eval_lift (e : RudExpr n) (x : ZFSet.{u}) (v : Fin n → ZFSet.{u}) :
    e.lift.eval (Fin.cons x v) = e.eval v := by
  simp [lift, eval]

private theorem image_aux (m : ℕ) (a : RudExpr n)
    (f : (Fin m → ZFSet.{u}) → (Fin n → ZFSet.{u}) → ZFSet.{u})
    (hf : ∀ {k : ℕ} (s : Fin m → RudExpr k) (t : Fin n → RudExpr k),
      ∃ e : RudExpr k, ∀ v : Fin k → ZFSet.{u},
        e.eval v = f (fun i => (s i).eval v) (fun i => (t i).eval v)) :
    ∃ b : RudExpr n, ∀ (v : Fin n → ZFSet.{u}) (x : ZFSet.{u}),
      x ∈ b.eval v ↔ ∃ w : Fin m → ZFSet.{u}, (∀ i, w i ∈ a.eval v) ∧ f w v = x := by
  induction m generalizing n with
  | zero =>
    obtain ⟨e, he⟩ := hf Fin.elim0 (fun i => .var i)
    refine ⟨sing e, fun v x => ?_⟩
    rw [eval_sing, mem_singleton, he]
    constructor
    · rintro rfl
      exact ⟨_, fun i => Fin.elim0 i, rfl⟩
    · rintro ⟨w, _, rfl⟩
      exact congrArg (fun u => f u v) (Subsingleton.elim _ _)
  | succ m ih =>
    let g := fun (w : Fin m → ZFSet.{u}) (v : Fin (n + 1) → ZFSet.{u}) =>
      f (Fin.cons (v 0) w) (fun i => v i.succ)
    have hg : ∀ {k : ℕ} (s : Fin m → RudExpr k) (t : Fin (n + 1) → RudExpr k),
        ∃ e : RudExpr k, ∀ v : Fin k → ZFSet.{u},
          e.eval v = g (fun i => (s i).eval v) (fun i => (t i).eval v) := by
      intro k s t
      obtain ⟨e, he⟩ := hf (Fin.cons (t 0) s) (fun i => t i.succ)
      refine ⟨e, fun v => ?_⟩
      rw [he]
      unfold g
      congr 1
      funext i
      cases i using Fin.cases <;> simp
    obtain ⟨b, hb⟩ := ih a.lift g hg
    refine ⟨bUnion a b, fun v x => ?_⟩
    simp only [mem_eval_bUnion, hb, eval_lift, g, Fin.cons_zero, Fin.cons_succ]
    constructor
    · rintro ⟨z, hz, w, hw, rfl⟩
      refine ⟨Fin.cons z w, ?_, rfl⟩
      intro i
      cases i using Fin.cases with
      | zero => exact hz
      | succ i => exact hw i
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w 0, hw 0, fun i => w i.succ, fun i => hw i.succ, ?_⟩
      congr 1
      funext i
      cases i using Fin.cases <;> simp

theorem exists_image (e : RudExpr n) :
    ∃ b : RudExpr 1, ∀ (t x : ZFSet.{u}),
      x ∈ b.eval ![t] ↔ ∃ v : Fin n → ZFSet.{u}, (∀ i, v i ∈ t) ∧ e.eval v = x := by
  obtain ⟨b, hb⟩ := image_aux n (.var (0 : Fin 1)) (fun w _ => e.eval.{u} w)
    (fun s _ => ⟨.comp e s, fun _ => rfl⟩)
  exact ⟨b, fun t x => hb ![t] x⟩

def after (b c : RudExpr 1) : RudExpr 1 := .comp b (fun _ => c)

@[simp] theorem eval_after (b c : RudExpr 1) (t : ZFSet.{u}) :
    (b.after c).eval ![t] = b.eval ![c.eval ![t]] := by
  rw [after, eval]
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

structure Covers (e : RudExpr n) (t s : ZFSet.{u}) : Prop where
  transitive : s.IsTransitive
  subset : t ⊆ s
  values : ∀ v : Fin n → ZFSet.{u}, (∀ i, v i ∈ t) → e.eval v ∈ s

private theorem combine (f : Fin n → RudExpr 1) :
    ∃ b : RudExpr 1, ∀ t : ZFSet.{u}, t.IsTransitive →
      (∀ i, ((f i).eval ![t]).IsTransitive) →
      (b.eval ![t]).IsTransitive ∧ t ⊆ b.eval ![t] ∧ ∀ i, (f i).eval ![t] ⊆ b.eval ![t] := by
  induction n with
  | zero => exact ⟨.var 0, fun _ ht _ => ⟨ht, le_rfl, fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih (fun i => f i.succ)
    refine ⟨join (f 0) b, fun t ht hf => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hb t ht (fun i => hf i.succ)
    rw [eval_join]
    refine ⟨(hf 0).union h₁, fun _ hx => mem_union.mpr (.inr (h₂ hx)), ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact fun _ hx => mem_union.mpr (.inl hx)
    | succ i => exact fun _ hx => mem_union.mpr (.inr (h₃ i hx))

private theorem adjoin_image (e : RudExpr n) (b : RudExpr 1)
    (hb : ∀ t : ZFSet.{u}, t.IsTransitive →
      (b.eval ![t]).IsTransitive ∧ t ⊆ b.eval ![t] ∧
      ∀ v : Fin n → ZFSet.{u}, (∀ i, v i ∈ t) → e.eval v ⊆ b.eval ![t]) :
    ∃ c : RudExpr 1, ∀ t : ZFSet.{u}, t.IsTransitive → e.Covers t (c.eval ![t]) := by
  obtain ⟨d, hd⟩ := exists_image.{u} e
  refine ⟨b.join d, fun t ht => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hb t ht
  rw [eval_join]
  refine ⟨?_, fun _ hx => mem_union.mpr (.inl (h₂ hx)),
    fun v hv => mem_union.mpr (.inr ((hd t _).mpr ⟨v, hv, rfl⟩))⟩
  intro x hx y hy
  apply mem_union.mpr
  left
  rcases mem_union.mp hx with hx | hx
  · exact h₁.mem_trans hy hx
  · obtain ⟨v, hv, rfl⟩ := (hd t x).mp hx
    exact h₃ v hv hy

theorem exists_cover (e : RudExpr n) :
    ∃ b : RudExpr 1, ∀ t : ZFSet.{u}, t.IsTransitive → e.Covers t (b.eval ![t]) := by
  induction e with
  | var i => exact ⟨.var 0, fun _ ht => ⟨ht, le_rfl, fun _ hv => hv i⟩⟩
  | upair a b ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    refine adjoin_image _ (c.join d) ?_
    intro t ht
    have h := hc t ht
    have k := hd t ht
    rw [eval_join]
    refine ⟨h.transitive.union k.transitive, fun _ hx => mem_union.mpr (.inl (h.subset hx)), ?_⟩
    intro v hv x hx
    rw [eval, mem_pair] at hx
    rcases hx with rfl | rfl
    · exact mem_union.mpr (.inl (h.values v hv))
    · exact mem_union.mpr (.inr (k.values v hv))
  | diff a b ha _ =>
    obtain ⟨c, hc⟩ := ha
    refine adjoin_image _ c ?_
    intro t ht
    have h := hc t ht
    refine ⟨h.transitive, h.subset, ?_⟩
    intro v hv x hx
    rw [eval, mem_sdiff] at hx
    exact h.transitive.mem_trans hx.1 (h.values v hv)
  | comp f args hf hargs =>
    obtain ⟨c, hc⟩ := hf
    choose bs hbs using hargs
    obtain ⟨b, hb⟩ := combine.{u} bs
    refine ⟨c.after b, fun t ht => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hb t ht (fun i => (hbs i t ht).transitive)
    have h := hc _ h₁
    rw [eval_after]
    exact ⟨h.transitive, fun _ hx => h.subset (h₂ hx),
      fun v hv => h.values _ (fun i => h₃ i ((hbs i t ht).values v hv))⟩
  | bUnion a g ha hg =>
    obtain ⟨b, hb⟩ := ha
    obtain ⟨c, hc⟩ := hg
    refine adjoin_image _ (c.after b) ?_
    intro t ht
    have h := hb t ht
    have k := hc _ h.transitive
    rw [eval_after]
    refine ⟨k.transitive, fun _ hx => k.subset (h.subset hx), ?_⟩
    intro v hv x hx
    obtain ⟨z, hz, hx⟩ := mem_eval_bUnion.mp hx
    refine k.transitive.mem_trans hx (k.values _ ?_)
    intro i
    cases i using Fin.cases with
    | zero => exact h.transitive.mem_trans hz (h.values v hv)
    | succ i => exact h.subset (hv i)

end RudExpr

variable {T R x : ZFSet.{u}} {n : ℕ}

def HasTransitiveCover (R x : ZFSet.{u}) : Prop :=
  ∃ t ∈ R, t.IsTransitive ∧ x ∈ t

theorem RudClosed.tuple_cover (h : RudClosed R) (h0 : (∅ : ZFSet) ∈ R)
    {v : Fin n → ZFSet.{u}} (hv : ∀ i, HasTransitiveCover R (v i)) :
    ∃ t ∈ R, t.IsTransitive ∧ ∀ i, v i ∈ t := by
  induction n with
  | zero => exact ⟨∅, h0, isTransitive_empty, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a, ha, ha', ha₀⟩ := hv 0
    obtain ⟨b, hb, hb', hb₁⟩ := ih (v := fun i => v i.succ) (fun i => hv i.succ)
    refine ⟨a ∪ b, h.union ha hb, ha'.union hb', ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact mem_union.mpr (.inl ha₀)
    | succ i => exact mem_union.mpr (.inr (hb₁ i))

theorem rudClosure_cover (ht : T.IsTransitive) (hT : T ∈ rudClosure T)
    (hx : x ∈ rudClosure T) : HasTransitiveCover (rudClosure T) x := by
  have h := rudClosed_rudClosure T
  have h0 : (∅ : ZFSet) ∈ rudClosure T := by
    have hd : T \ T = ∅ := by ext; simp
    rw [← hd]
    exact h.diff hT hT
  refine rudClosure_induction (P := HasTransitiveCover (rudClosure T)) hx
    (fun _ hy => ⟨T, hT, ht, hy⟩) ?_
  intro n e v hv ih
  obtain ⟨t, ht, ht', hv'⟩ := h.tuple_cover h0 ih
  obtain ⟨b, hb⟩ := RudExpr.exists_cover.{u} e
  have hc := hb t ht'
  refine ⟨b.eval ![t], h b _ ?_, hc.transitive, hc.values v hv'⟩
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact ht

end

end OrdinalRecursion
