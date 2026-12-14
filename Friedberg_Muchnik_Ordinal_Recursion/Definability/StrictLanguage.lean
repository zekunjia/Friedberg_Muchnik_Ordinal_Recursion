module

public import Friedberg_Muchnik_Ordinal_Recursion.Definability.NormalForm
public import Friedberg_Muchnik_Ordinal_Recursion.Definability.Transcript
public import Friedberg_Muchnik_Ordinal_Recursion.Eval.TermListing

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order Eval Transcript

universe u

variable {β μ : Ordinal.{u}} {n : ℕ}

theorem SigmaTwo.finite_or {α Γ : Type u} [Nonempty α] {R : α → α → Prop} {v : Scope Γ α}
    {n : ℕ} {p : Fin n → Γ → Prop} {x : Γ → α} (t : Term v x)
    (b : ∀ i, SigmaTwo R v (p i)) : SigmaTwo R v (fun w => ∃ i, p i w) := by
  induction n with
  | zero =>
    exact (SigmaOne.matrix (Bounded.eq t t).neg).strict.congr fun _ =>
      ⟨fun e => (e rfl).elim, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | succ n ih =>
    exact ((b 0).disj (ih (p := fun i => p i.succ) fun i => b _)).congr
      fun w => (Fin.exists_fin_succ (P := fun i => p i w)).symm

structure StrictLanguage (β : Ordinal.{u}) (n : ℕ) where
  call : Fin n → Obj β → Obj β → Obj β → Prop
  strict : ∀ i, SigmaTwo Mem (coords 3) (fun w => call i (w 0) (w 1) (w 2))
  unique : ∀ i a b z t, call i a b z → call i a b t → z = t

namespace StrictLanguage

variable (h : IsSuccLimit β) (c : OrdinalCodes β μ) (L : StrictLanguage β n)

def Invoke (i : Fin n) (D k z : Obj β) : Prop :=
  ∃ p a b x y, c.split k p (tag h (i.val + 1)) ∧ c.split p a b ∧
    Mem a k ∧ Mem b k ∧ Mem (pair a x) D ∧ Mem (pair b y) D ∧ L.call i x y z

def Rule (D r : Obj β) : Prop :=
  ∃ k z, r = pair k z ∧ Cut μ k ∧
    (c.split k z (tag h 0) ∨ ∃ i, L.Invoke h c i D k z)

theorem invoke_strict (i : Fin n) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
    {D k z : Γ → Obj β} (hd : Term v D) (hk : Term v k) (hz : Term v z) :
    SigmaTwo Mem v (fun w => L.Invoke h c i (D w) (k w) (z w)) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have d := hd.lift.lift.lift.lift.lift
  have u := hk.lift.lift.lift.lift.lift
  have t := hz.lift.lift.lift.lift.lift
  have p := (Term.last (v := v)).lift.lift.lift.lift
  have a := (Term.last (v := Bind v)).lift.lift.lift
  have b := (Term.last (v := Bind (Bind v))).lift.lift
  have x := (Term.last (v := Bind (Bind (Bind v)))).lift
  have y := Term.last (v := Bind (Bind (Bind (Bind v))))
  have step := (L.strict i).subst (s := Bind (Bind (Bind (Bind (Bind v)))))
    (f := fun w => ![w.1.2, w.2, z w.1.1.1.1.1]) (by
      rintro _ ⟨j, rfl⟩
      refine Fin.cases x (fun k => ?_) j
      refine Fin.cases y (fun l => ?_) k
      exact Fin.cases t (fun m => Fin.elim0 m) l)
  have sx := (SigmaOne.matrix ((simple_pair a.simple x.simple).mem d.simple)).strict
  have sy := (SigmaOne.matrix ((simple_pair b.simple y.simple).mem d.simple)).strict
  have f := (SigmaOne.matrix (.mem a u)).strict.conj
    ((SigmaOne.matrix (.mem b u)).strict.conj (sx.conj (sy.conj step)))
  exact ((c.native.apply u p (.param (tag h (i.val + 1)))).strict.conj
    ((c.native.apply p a b).strict.conj f)).ex.ex.ex.ex.ex

theorem rule_strict : StrictGraph Mem (L.Rule h c) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have D := (@Term.coord (Obj β) 2 0).lift.lift
  have r := (@Term.coord (Obj β) 2 1).lift.lift
  have k := (Term.last (v := coords (α := Obj β) 2)).lift
  have z := Term.last (v := Bind (coords (α := Obj β) 2))
  have e := r.simple.eq (simple_pair k.simple z.simple)
  have f := SigmaTwo.finite_or (R := Mem) k
    (p := fun i w => L.Invoke h c i (w.1.1 0) w.1.2 w.2)
    (fun i => L.invoke_strict h c i (D := fun w => w.1.1 0) (k := fun w => w.1.2)
      (z := Prod.snd) D k z)
  exact ((SigmaOne.matrix e).strict.conj ((SigmaOne.matrix (Bounded.cut h c.bound k)).strict.conj
    ((c.native.apply k z (.param (tag h 0))).strict.disj f))).ex.ex

def Works (E : Obj β → Obj β → Prop) (k z : Obj β) : Prop :=
  Cut μ k ∧ (c.split k z (tag h 0) ∨
    ∃ i : Fin n, ∃ p a b x y, c.split k p (tag h (i.val + 1)) ∧ c.split p a b ∧
      Mem a k ∧ Mem b k ∧ E a x ∧ E b y ∧ L.call i x y z)

theorem recursive : ∃ E, StrictGraph Mem E ∧ ∀ k z, E k z ↔ L.Works h c E k z := by
  obtain ⟨Q, nQ, et⟩ := (L.rule_strict h c).rejection h
  let E := fun k z => Derives Q (pair k z)
  refine ⟨E, derives_strict h nQ (simple_pair (Term.coord 0).simple (Term.coord 1).simple),
    fun k z => ⟨?_, ?_⟩⟩
  · rintro ⟨D, W, B, ok, m⟩
    obtain ⟨A, t, sub, no⟩ := ok.row m
    obtain ⟨u, v, e, ck, rule⟩ := (et A _).mpr ⟨t, no⟩
    obtain ⟨rfl, rfl⟩ := pair_eq.mp e
    refine ⟨ck, rule.imp_right ?_⟩
    rintro ⟨i, p, a, b, x, y, r, s, ma, mb, ex, ey, t⟩
    exact ⟨i, p, a, b, x, y, r, s, ma, mb, ⟨D, W, B, ok, sub _ ex⟩,
      ⟨D, W, B, ok, sub _ ey⟩, t⟩
  · rintro ⟨ck, leaf | ⟨i, p, a, b, x, y, r, s, ma, mb, ex, ey, t⟩⟩
    · exact (empty h).append ((et _ _).mp ⟨_, _, rfl, ck, .inl leaf⟩)
    · obtain ⟨D, W, B, ok, m⟩ := ex
      obtain ⟨D', W', B', ok', m'⟩ := ey
      exact (ok.merge h ok').append ((et _ _).mp ⟨_, _, rfl, ck,
        .inr ⟨i, p, a, b, x, y, r, s, ma, mb, ((ops h).union_spec _ _ _).mpr (.inl m),
          ((ops h).union_spec _ _ _).mpr (.inr m'), t⟩⟩)

structure Listing (c : OrdinalCodes β μ) (L : StrictLanguage β n)
    (E : Obj β → Obj β → Prop) : Prop where
  strict : StrictGraph Mem E
  domain : ∀ k x, E k x → Cut μ k
  single : ∀ k x y, E k x → E k y → x = y
  leaf : ∀ i, Cut μ i → ∃ k, E k i
  least : ∀ K : Set (Obj β), (∀ i, Cut μ i → i ∈ K) →
    (∀ i a b y, a ∈ K → b ∈ K → L.call i a b y → y ∈ K) → ∀ k x, E k x → x ∈ K
  closed : ∀ i a b y, (∃ k, E k a) → (∃ k, E k b) → L.call i a b y → ∃ k, E k y

theorem single {E : Obj β → Obj β → Prop}
    (eq : ∀ k z, E k z ↔ L.Works h c E k z) :
    ∀ k x y, E k x → E k y → x = y := by
  intro k
  induction k using (InvImage.wf (fun k : Obj β => k.val.rank) wellFounded_lt).induction with
  | h k ih =>
    intro x y hx hy
    rcases ((eq k x).mp hx).2 with g | ⟨i, p, a, b, s, t, r, u, ma, mb, m, f, hx⟩
    · rcases ((eq k y).mp hy).2 with g' | ⟨j, _, _, _, _, _, d, _⟩
      · exact (c.unique _ _ _ _ _ g g').1
      · have bad := (tag_eq h).mp (c.unique _ _ _ _ _ g d).2
        omega
    · rcases ((eq k y).mp hy).2 with g' | ⟨j, q, a', b', s', t', v, u', _, _, m', f', hy⟩
      · have bad := (tag_eq h).mp (c.unique _ _ _ _ _ r g').2
        omega
      · obtain ⟨rfl, tags⟩ := c.unique _ _ _ _ _ r v
        have ij : i = j := Fin.ext (Nat.succ.inj ((tag_eq h).mp tags))
        subst j
        obtain ⟨rfl, rfl⟩ := c.unique _ _ _ _ _ u u'
        have left : s = s' := ih a (ZFSet.rank_lt_of_mem ma) _ _ m m'
        have right : t = t' := ih b (ZFSet.rank_lt_of_mem mb) _ _ f f'
        subst s' t'
        exact L.unique _ _ _ _ _ hx hy

include h in
theorem listing : ∃ E, Listing c L E := by
  obtain ⟨E, nE, eq⟩ := L.recursive h c
  have dom : ∀ k x, E k x → Cut μ k := fun k x t => ((eq k x).mp t).1
  refine ⟨E, nE, dom, L.single h c eq, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨k, ck, r, _⟩ := c.pack _ _ hi (Language.tag_small h c 0)
    exact ⟨k, (eq k i).mpr ⟨ck, .inl r⟩⟩
  · intro K leaf step k
    induction k using (InvImage.wf (fun k : Obj β => k.val.rank) wellFounded_lt).induction with
    | h k ih =>
      intro z u
      rcases ((eq k z).mp u).2 with r | ⟨i, p, a, b, s, t, _, _, ma, mb, m, f, q⟩
      · exact leaf _ (c.first k z _ (dom _ _ u) r)
      · exact step i s t z (ih a (ZFSet.rank_lt_of_mem ma) s m)
          (ih b (ZFSet.rank_lt_of_mem mb) t f) q
  · rintro i s t z ⟨a, ea⟩ ⟨b, eb⟩ q
    obtain ⟨p, cp, u, left, right, _⟩ := c.pack _ _ (dom _ _ ea) (dom _ _ eb)
    obtain ⟨k, ck, r, _, _, less⟩ := c.pack _ _ cp (Language.tag_small h c (i.val + 1))
    have ne : (tag h (i.val + 1)).val ≠ ∅ := by
      intro bad
      have e : tag h (i.val + 1) = tag h 0 := Subtype.ext (by
        change ((↑(i.val + 1) : Ordinal.{u}).toZFSet) = (↑(0 : ℕ) : Ordinal.{u}).toZFSet
        rw [Nat.cast_zero, toZFSet_zero]
        exact bad)
      exact Nat.succ_ne_zero _ ((tag_eq h).mp e)
    have pk := less ne
    have lt (x : Obj β) (cx : Cut μ x) (sub : ∀ z, Mem z x → Mem z p) : Mem x k := by
      obtain ⟨i, hi, rfl⟩ := (cut_iff h c.bound x).mp cx
      obtain ⟨j, hj, rfl⟩ := (cut_iff h c.bound p).mp cp
      obtain ⟨l, hl, rfl⟩ := (cut_iff h c.bound k).mp ck
      apply (point_mem h _ _).mpr
      have ij : i ≤ j := by
        by_contra! bad
        have m := sub (point h (hj.trans_le c.bound)) ((point_mem h _ _).mpr bad)
        exact (lt_irrefl j) ((point_mem h _ _).mp m)
      exact ij.trans_lt ((point_mem h _ _).mp pk)
    exact ⟨k, (eq k z).mpr ⟨ck, .inr ⟨i, p, a, b, s, t, r, u,
      lt a (dom _ _ ea) left, lt b (dom _ _ eb) right, ea, eb, q⟩⟩⟩

end StrictLanguage

end

end OrdinalRecursion
