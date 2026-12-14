module

public import Friedberg_Muchnik_Ordinal_Recursion.StrictHull.Generation

namespace OrdinalRecursion.StrictHull

@[expose] public section

open Ordinal Order ZFSet Transcript

universe u

variable {β : Ordinal.{u}} {n : ℕ} {P : Obj β → Obj β → Prop} {a : Fin n → Obj β}
  {d x y z u v : Obj β}

inductive Reach {n : ℕ} (P : Obj β → Obj β → Prop) (a : Fin n → Obj β) (d : Obj β) : Obj β → Prop
  | load (x : Obj β) (hx : Mem x d) : Reach P a d x
  | constant (i : Fin n) : Reach P a d (a i)
  | basis (i : Fin 7) {x y : Obj β} (hx : Reach P a d x) (hy : Reach P a d y) :
      Reach P a d (Eval.op i x y)
  | select {x z : Obj β} (hx : Reach P a d x) (t : P x z) : Reach P a d z

theorem Reach.least {H : Set (Obj β)} (base : ∀ x, Mem x d → x ∈ H) (c : ∀ i, a i ∈ H)
    (b : BasisClosed H) (s : ∀ x y, x ∈ H → P x y → y ∈ H) (r : Reach P a d x) : x ∈ H := by
  induction r with
  | load x hx => exact base x hx
  | constant i => exact c i
  | basis i _ _ hx hy => exact b i _ _ hx hy
  | select _ t hx => exact s _ _ hx t

def Operation (P : Obj β → Obj β → Prop) (x y z : Obj β) : Prop :=
  P x z ∨ ∃ i, Eval.op i x y = z

def Branch (P : Obj β → Obj β → Prop) (D d z t : Obj β) : Prop :=
  ∃ x y u v, t = Eval.pair (Eval.triple d x u) (Eval.triple d y v) ∧
    Mem (Eval.triple d x u) D ∧ Mem (Eval.triple d y v) D ∧ Operation P x y z

def Local (P : Obj β → Obj β → Prop) (a : Fin n → Obj β) (D r : Obj β) : Prop :=
  ∃ d z t, r = Eval.triple d z t ∧ (Mem z d ∨ (∃ i, z = a i) ∨ Branch P D d z t)

theorem operation_strict (h : IsSuccLimit β) (p : Unary P) {Γ : Type (u + 1)}
    {v : Scope Γ (Obj β)} {x y z : Γ → Obj β} (hx : Term v x) (hy : Term v y)
    (hz : Term v z) : SigmaTwo Mem v (fun w => Operation P (x w) (y w) (z w)) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  exact (p.strict.apply hx hz).disj (SigmaTwo.finite_or hx
    (p := fun i w => Eval.op i (x w) (y w) = z w) fun i =>
      (SigmaOne.matrix
        ((Eval.simple_binary (FamilyBasis.basisExpr i) hx.simple hy.simple).eq hz.simple)).strict)

theorem branch_strict (h : IsSuccLimit β) (p : Unary P) {Γ : Type (u + 1)}
    {v : Scope Γ (Obj β)} {D d z t : Γ → Obj β} (hD : Term v D) (hd : Term v d)
    (hz : Term v z) (ht : Term v t) :
    SigmaTwo Mem v (fun w => Branch P (D w) (d w) (z w) (t w)) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have d' := hd.lift.lift.lift.lift
  have s := hD.lift.lift.lift.lift.simple
  have x := (Term.last (v := v)).lift.lift.lift
  have y := (Term.last (v := Bind v)).lift.lift
  have u := (Term.last (v := Bind (Bind v))).lift
  have tx := Eval.simple_triple_of_terms d' x u
  have ty := Eval.simple_triple_of_terms d' y .last
  have eq := ht.lift.lift.lift.lift.simple.eq (Eval.simple_pair tx ty)
  have op := operation_strict h p x y hz.lift.lift.lift.lift
  exact ((SigmaOne.matrix eq).strict.conj ((SigmaOne.matrix (tx.mem s)).strict.conj
    ((SigmaOne.matrix (ty.mem s)).strict.conj op))).ex.ex.ex.ex

theorem local_strict (h : IsSuccLimit β) (p : Unary P) (a : Fin n → Obj β) :
    StrictGraph Mem (Local P a) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have D := (@Term.coord (Obj β) 2 0).lift.lift.lift
  have r := (@Term.coord (Obj β) 2 1).lift.lift.lift
  have d := (Term.last (v := coords (α := Obj β) 2)).lift.lift
  have z := (Term.last (v := Bind (coords (α := Obj β) 2))).lift
  have eq := r.simple.eq (Eval.simple_triple_of_terms d z .last)
  have c := SigmaTwo.finite_or (R := Mem) z (p := fun i w => w.1.2 = a i)
    (fun i => (SigmaOne.matrix (.eq z (.param (a i)))).strict)
  exact ((SigmaOne.matrix eq).strict.conj ((SigmaOne.matrix (.mem z d)).strict.disj
    (c.disj (branch_strict h p D d z .last)))).ex.ex.ex

theorem left_rank (x y : Obj β) : x.val.rank < (Eval.pair x y).val.rank :=
  (rank_lt_of_mem (mem_singleton.mpr (rfl : x.val = x.val))).trans
    (rank_lt_of_mem (mem_pair.mpr (.inl rfl)))

theorem right_rank (x y : Obj β) : y.val.rank < (Eval.pair x y).val.rank :=
  (rank_lt_of_mem (mem_pair.mpr (.inr (rfl : y.val = y.val)) :
      y.val ∈ ({x.val, y.val} : ZFSet))).trans (rank_lt_of_mem (mem_pair.mpr (.inr rfl)))

variable {Q : Obj β → Obj β → Obj β → Prop}

theorem sound (eq : ∀ D r, Local P a D r ↔ ∃ w, ¬ Q D r w)
    (r : Derives Q (Eval.triple d z u)) : Reach P a d z := by
  induction u using (InvImage.wf (fun u : Obj β => u.val.rank) wellFounded_lt).induction
      generalizing z with
  | h u ih =>
    obtain ⟨D, W, B, ok, m⟩ := r
    obtain ⟨A, t, sub, no⟩ := ok.row m
    obtain ⟨d', z', u', e, g⟩ := (eq _ _).mpr ⟨t, no⟩
    obtain ⟨rfl, rfl, rfl⟩ := Eval.triple_eq.mp e
    rcases g with base | ⟨i, rfl⟩ | ⟨x, y, v, w, rfl, mx, my, op⟩
    · exact .load _ base
    · exact .constant i
    · have hx : Reach P a d x := ih v
        ((right_rank x v).trans ((right_rank d _).trans (left_rank _ _)))
        ⟨D, W, B, ok, sub _ mx⟩
      have hy : Reach P a d y := ih w
        ((right_rank y w).trans ((right_rank d _).trans (right_rank _ _)))
        ⟨D, W, B, ok, sub _ my⟩
      rcases op with t | ⟨i, rfl⟩
      · exact .select hx t
      · exact .basis i hx hy

theorem complete (h : IsSuccLimit β) (eq : ∀ D r, Local P a D r ↔ ∃ w, ¬ Q D r w)
    (r : Reach P a d z) : ∃ t, Derives Q (Eval.triple d z t) := by
  have step {x y z : Obj β} (hx : ∃ t, Derives Q (Eval.triple d x t))
      (hy : ∃ t, Derives Q (Eval.triple d y t)) (op : Operation P x y z) :
      ∃ t, Derives Q (Eval.triple d z t) := by
    obtain ⟨u, D, W, B, ok, mx⟩ := hx
    obtain ⟨v, D', W', B', ok', my⟩ := hy
    exact ⟨_, (ok.merge h ok').append ((eq _ _).mp ⟨d, z, _, rfl, .inr (.inr
      ⟨x, y, u, v, rfl, ((ops h).union_spec _ _ _).mpr (.inl mx),
        ((ops h).union_spec _ _ _).mpr (.inr my), op⟩)⟩)⟩
  induction r with
  | load x hx =>
    exact ⟨x, (Transcript.empty h).append ((eq _ _).mp ⟨_, _, _, rfl, .inl hx⟩)⟩
  | constant i =>
    exact ⟨d, (Transcript.empty h).append ((eq _ _).mp ⟨_, _, _, rfl, .inr (.inl ⟨i, rfl⟩)⟩)⟩
  | basis i _ _ hx hy => exact step hx hy (.inr ⟨i, rfl⟩)
  | select _ t hx => exact step hx hx (.inl t)

theorem reach_strict (h : IsSuccLimit β) (p : Unary P) (a : Fin n → Obj β) :
    StrictGraph Mem (Reach P a) := by
  obtain ⟨Q, nQ, eq⟩ := (local_strict h p a).rejection h
  have t := @Term.coord (Obj β) 2
  apply (derives_strict h nQ (Eval.simple_triple_of_terms (t 0).lift (t 1).lift .last)).ex.congr
  intro w
  exact ⟨fun ⟨_, r⟩ => sound eq r, complete h eq⟩

end
end OrdinalRecursion.StrictHull
