module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Levels

namespace OrdinalRecursion

@[expose] public section

universe u

open ZFSet

variable {β : Ordinal.{u}} {Γ Δ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {s : Scope Δ (Obj β)} {x y : Γ → Obj β} {f : Δ → Γ}

theorem obj_ext {x y : Obj β} (h : ∀ z : Obj β, Mem z x ↔ Mem z y) : x = y := by
  apply Subtype.ext
  ext z
  exact ⟨fun hx => (h (objOfMem (y := x) hx)).mp hx,
    fun hy => (h (objOfMem (y := y) hy)).mpr hy⟩

def Simple (v : Scope Γ (Obj β)) (x : Γ → Obj β) : Prop :=
  ∀ ⦃Δ : Type (u + 1)⦄ ⦃s : Scope Δ (Obj β)⦄ ⦃f : Δ → Γ⦄, Subst v s f →
    ∀ ⦃p : Δ × Obj β → Prop⦄, Bounded Mem (Bind s) p →
      Bounded Mem s (fun w => ∀ z, Mem z (x (f w)) → p (w, z))

theorem Term.simple (h : Term v x) : Simple v x := by
  intro Δ s f hf p hp
  exact .ball (h.subst hf) hp

namespace Simple

theorem subst (hx : Simple v x) (hf : Subst v s f) :
    Simple s (fun w => x (f w)) := by
  intro _ _ g hg _ hp
  exact hx (f := fun w => f (g w)) (fun h => (hf h).subst hg) hp

theorem lift (hx : Simple v x) : Simple (Bind v) (fun w => x w.1) :=
  hx.subst (f := Prod.fst) (fun h => .var (.prev h))

theorem ball (hx : Simple v x) {p : Γ × Obj β → Prop} (hp : Bounded Mem (Bind v) p) :
    Bounded Mem v (fun w => ∀ z, Mem z (x w) → p (w, z)) :=
  hx (f := id) (fun h => .var h) hp

theorem bex (hx : Simple v x) {p : Γ × Obj β → Prop} (hp : Bounded Mem (Bind v) p) :
    Bounded Mem v (fun w => ∃ z, Mem z (x w) ∧ p (w, z)) := by
  apply (hx.ball hp.neg).neg.congr
  intro w
  simp

theorem mem_term (hx : Simple v x) (hy : Term v y) :
    Bounded Mem v (fun w => Mem (y w) (x w)) := by
  apply (hx.bex (.eq .last hy.lift)).congr
  intro w
  simp

theorem eq (hx : Simple v x) (hy : Simple v y) :
    Bounded Mem v (fun w => x w = y w) := by
  apply ((hx.ball (hy.lift.mem_term .last)).conj (hy.ball (hx.lift.mem_term .last))).congr
  intro w
  constructor
  · rintro ⟨h, k⟩
    exact obj_ext fun z => ⟨h z, k z⟩
  · intro h
    simp only [h, imp_self, implies_true, and_self]

theorem mem (hx : Simple v x) (hy : Simple v y) :
    Bounded Mem v (fun w => Mem (x w) (y w)) := by
  apply (hy.bex (hx.lift.eq Term.last.simple)).congr
  intro w
  simp

end Simple

def SimpleSubst (v : Scope Γ (Obj β)) (s : Scope Δ (Obj β)) (f : Δ → Γ) : Prop :=
  ∀ ⦃x⦄, v x → Simple s (fun w => x (f w))

theorem SimpleSubst.term (hf : SimpleSubst v s f) (hx : Term v x) :
    Simple s (fun w => x (f w)) := by
  cases hx with
  | var h => exact hf h
  | param a => exact (Term.param a).simple

theorem SimpleSubst.bind (hf : SimpleSubst v s f) :
    SimpleSubst (Bind v) (Bind s) (fun w => (f w.1, w.2)) := by
  intro t ht
  cases ht with
  | last => exact Term.last.simple
  | prev h => exact (hf h).lift

theorem Bounded.subst_simple {p : Γ → Prop} (hp : Bounded Mem v p)
    (hf : SimpleSubst v s f) : Bounded Mem s (fun w => p (f w)) := by
  induction hp generalizing Δ with
  | eq hx hy => exact (hf.term hx).eq (hf.term hy)
  | mem hx hy => exact (hf.term hx).mem (hf.term hy)
  | neg _ ih => exact .neg (ih hf)
  | conj _ _ ih ik => exact .conj (ih hf) (ik hf)
  | ball hx _ ih => exact (hf.term hx).ball (ih hf.bind)

theorem SigmaOne.subst_simple {p : Γ → Prop} (hp : SigmaOne Mem v p)
    (hf : SimpleSubst v s f) : SigmaOne Mem s (fun w => p (f w)) := by
  induction hp generalizing Δ with
  | matrix b => exact .matrix (b.subst_simple hf)
  | ex _ ih => exact .ex (ih hf.bind)

theorem Bounded.subst_last {p : Γ × Obj β → Prop} (hp : Bounded Mem (Bind v) p)
    (hx : Simple v x) : Bounded Mem v (fun w => p (w, x w)) := by
  apply hp.subst_simple (f := fun w => (w, x w))
  intro t ht
  cases ht with
  | last => exact hx
  | prev h => exact (Term.var h).simple

namespace RudExpr

variable {n : ℕ}

noncomputable def evalObj (e : RudExpr n) (a : Fin n → Obj β) : Obj β :=
  ⟨e.eval (fun i => (a i).val), S_rudClosed β e _ (fun i => (a i).property)⟩

theorem mem_evalObj_upair {a b : RudExpr n} {w : Fin n → Obj β} {z : Obj β} :
    Mem z ((upair a b).evalObj w) ↔ z = a.evalObj w ∨ z = b.evalObj w := by
  simp only [Mem, evalObj, eval, mem_pair, ← Subtype.val_inj]

theorem mem_evalObj_diff {a b : RudExpr n} {w : Fin n → Obj β} {z : Obj β} :
    Mem z ((diff a b).evalObj w) ↔ Mem z (a.evalObj w) ∧ ¬ Mem z (b.evalObj w) :=
  mem_sdiff

theorem mem_evalObj_bUnion {a : RudExpr n} {g : RudExpr (n + 1)}
    {w : Fin n → Obj β} {z : Obj β} :
    Mem z ((bUnion a g).evalObj w) ↔
      ∃ t : Obj β, Mem t (a.evalObj w) ∧ Mem z (g.evalObj (Fin.cons t w)) := by
  have he (t : Obj β) : (fun i => ((Fin.cons t w : Fin (n + 1) → Obj β) i).val) =
      Fin.cons t.val (fun i => (w i).val) := by
    funext i
    cases i using Fin.cases <;> simp
  simp only [Mem, evalObj, mem_eval_bUnion, he]
  constructor
  · rintro ⟨t, ht, hz⟩
    exact ⟨objOfMem (y := a.evalObj w) ht, ht, hz⟩
  · rintro ⟨t, ht, hz⟩
    exact ⟨t.val, ht, hz⟩

theorem simple (e : RudExpr n) {a : Γ → Fin n → Obj β}
    (ha : ∀ i, Simple v (fun w => a w i)) : Simple v (fun w => e.evalObj (a w)) := by
  induction e generalizing Γ with
  | var i => exact ha i
  | upair r t hr ht =>
    intro Δ s f hf p hp
    have h₁ := (hr ha).subst hf
    have h₂ := (ht ha).subst hf
    apply ((hp.subst_last h₁).conj (hp.subst_last h₂)).congr
    intro w
    simp only [mem_evalObj_upair]
    constructor
    · rintro ⟨h, k⟩ z (rfl | rfl)
      · exact h
      · exact k
    · intro h
      exact ⟨h _ (.inl rfl), h _ (.inr rfl)⟩
  | diff r t hr ht =>
    intro Δ s f hf p hp
    have h₁ := (hr ha).subst hf
    have h₂ := (ht ha).subst hf
    apply (h₁.ball ((h₂.lift.mem_term .last).disj hp)).congr
    intro w
    simp only [mem_evalObj_diff]
    constructor
    · rintro h z ⟨hz, hn⟩
      exact (h z hz).resolve_left hn
    · intro h z hz
      exact or_iff_not_imp_left.mpr fun hn => h z ⟨hz, hn⟩
  | comp r args hr hargs =>
    exact hr (a := fun w i => (args i).evalObj (a w)) (fun i => hargs i ha)
  | @bUnion n r g hr hg =>
    intro Δ s f hf p hp
    have h₁ := (hr ha).subst hf
    let b : Δ × Obj β → Fin (n + 1) → Obj β := fun w => Fin.cons w.2 (a (f w.1))
    have h₂ : Simple (Bind s) (fun w => g.evalObj (b w)) := by
      apply hg
      intro i
      cases i using Fin.cases with
      | zero => exact Term.last.simple
      | succ i => exact ((ha i).subst hf).lift
    have hp' : Bounded Mem (Bind (Bind s)) (fun w => p (w.1.1, w.2)) :=
      hp.subst (Subst.bind (s := Bind s) (f := Prod.fst) (fun h => .var (.prev h)))
    apply (h₁.ball (h₂.ball hp')).congr
    intro w
    simp only [mem_evalObj_bUnion]
    constructor
    · rintro h z ⟨y, hy, hz⟩
      exact h y hy z hz
    · intro h y hy z hz
      exact h z ⟨y, hy, hz⟩

theorem bounded_graph (e : RudExpr n) {a : Γ → Fin n → Obj β}
    (ha : ∀ i, Term v (fun w => a w i)) (hx : Term v x) :
    Bounded Mem v (fun w => x w = e.evalObj (a w)) :=
  hx.simple.eq (e.simple fun i => (ha i).simple)

theorem graph (e : RudExpr n) (β : Ordinal.{u}) :
    Bounded (@Mem β) (coords (n + 1))
      (fun w => w 0 = e.evalObj (fun i => w i.succ)) :=
  e.bounded_graph (fun i => .coord i.succ) (.coord 0)

end RudExpr

theorem Bounded.subst_rudExpr {n : ℕ} {p : Γ × Obj β → Prop}
    (hp : Bounded Mem (Bind v) p) (e : RudExpr n) {a : Γ → Fin n → Obj β}
    (ha : ∀ i, Term v (fun w => a w i)) :
    Bounded Mem v (fun w => p (w, e.evalObj (a w))) :=
  hp.subst_last (e.simple fun i => (ha i).simple)

end

end OrdinalRecursion
