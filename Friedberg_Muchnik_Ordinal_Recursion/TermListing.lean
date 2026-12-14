module

public import Friedberg_Muchnik_Ordinal_Recursion.Diagonal
public import Friedberg_Muchnik_Ordinal_Recursion.JensenHistory

@[expose] public section
namespace OrdinalRecursion

open Ordinal Order
universe u

theorem SigmaOne.finite_or {α Γ : Type u} [Nonempty α] {R : α → α → Prop} {v : Scope Γ α}
    {n : ℕ} {p : Fin n → Γ → Prop} {x : Γ → α} (t : Term v x)
    (b : ∀ i, SigmaOne R v (p i)) : SigmaOne R v (fun w => ∃ i, p i w) := by
  induction n with
  | zero =>
    exact (SigmaOne.matrix (Bounded.eq t t).neg).congr fun _ => ⟨fun e => (e rfl).elim,
      fun ⟨i, _⟩ => Fin.elim0 i⟩
  | succ n ih =>
    exact ((b 0).disj (ih (p := fun i => p i.succ) fun i => b _)).congr
      fun w => (Fin.exists_fin_succ (P := fun i => p i w)).symm

variable {β μ : Ordinal.{u}} {n : ℕ}

theorem binary_fixed (h : IsSuccLimit β) {P : Obj β → Obj β → Obj β → Prop}
    (b : Native3 Mem P) :
    ∃ e, ∀ x y, sectionOfCode h e (Eval.pair x y) ↔ P e x y := by
  let F := fun e z : Obj β => ∃ x y, z = Eval.pair x y ∧ P e x y
  have nf : Native2 Mem F := by
    have e := @Term.coord (Obj β) 2 0
    have z := @Term.coord (Obj β) 2 1
    have x := Term.last (v := coords (α := Obj β) 2)
    have q := z.lift.lift.simple.eq (Eval.simple_pair x.lift.simple Term.last.simple)
    exact ((SigmaOne.matrix q).conj (b.apply e.lift.lift x.lift .last)).ex.ex
  obtain ⟨e, he⟩ := self_reference h nf
  refine ⟨e, fun x y => (he _).trans ?_⟩
  constructor
  · rintro ⟨a, b, eq, p⟩
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.1 eq
    exact p
  · exact fun p => ⟨x, y, rfl, p⟩

structure OrdinalCodes (β μ : Ordinal.{u}) where
  bound : μ ≤ β
  limit : IsSuccLimit μ
  split : Obj β → Obj β → Obj β → Prop
  native : Native3 Mem split
  unique : ∀ k a b x y, split k a b → split k x y → a = x ∧ b = y
  first : ∀ k a b, Cut μ k → split k a b → Cut μ a
  pack : ∀ x y, Cut μ x → Cut μ y → ∃ k, Cut μ k ∧ split k x y ∧
    (∀ z, Mem z x → Mem z k) ∧ (∀ z, Mem z y → Mem z k) ∧
    (y.val ≠ ∅ → Mem x k)

structure Language (β : Ordinal.{u}) (n : ℕ) where
  load : Obj β → Obj β → Prop
  call : Fin n → Obj β → Obj β → Obj β → Prop
  native_load : Native2 Mem load
  native_call : ∀ i, Native3 Mem (call i)
  load_unique : ∀ k x y, load k x → load k y → x = y
  call_unique : ∀ i a b x y, call i a b x → call i a b y → x = y

namespace Language

variable (h : IsSuccLimit β) (c : OrdinalCodes β μ) (L : Language β n)

def invokes (i : Fin n) (e k z : Obj β) : Prop :=
  ∃ p a b x y, c.split k p (Eval.tag h (i.val + 1)) ∧ c.split p a b ∧
    Mem a k ∧ Mem b k ∧ sectionOfCode h e (Eval.pair a x) ∧
    sectionOfCode h e (Eval.pair b y) ∧ L.call i x y z

def rules (e k z : Obj β) : Prop :=
  Cut μ k ∧ ((∃ d, c.split k d (Eval.tag h 0) ∧ L.load d z) ∨ ∃ i, L.invokes h c i e k z)

theorem query {Γ : Type (u+1)} {v : Scope Γ (Obj β)} {e a x : Γ → Obj β}
    (he : Term v e) (ha : Term v a) (hx : Term v x) :
    SigmaOne Mem v (fun w => sectionOfCode h (e w) (Eval.pair (a w) (x w))) := by
  have b := FixedPoint.native h (universalTable_spec h)
  refine SigmaOne.subst_simple b (f := fun w => ![e w, Eval.pair (a w) (x w)]) ?_
  rintro _ ⟨i, rfl⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · exact he.simple
  · refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    exact Eval.simple_pair ha.simple hx.simple

theorem native_invokes (i : Fin n) : Native3 Mem (L.invokes h c i) := by
  let v : Scope (Fin 3 → Obj β) (Obj β) := coords 3
  have t := @Term.coord (Obj β) 3
  have e := (t 0).lift.lift.lift.lift.lift
  have k := (t 1).lift.lift.lift.lift.lift
  have z := (t 2).lift.lift.lift.lift.lift
  have p := (Term.last (v := v)).lift.lift.lift.lift
  have a := (Term.last (v := Bind v)).lift.lift.lift
  have b := (Term.last (v := Bind (Bind v))).lift.lift
  have x := (Term.last (v := Bind (Bind (Bind v)))).lift
  have y := Term.last (v := Bind (Bind (Bind (Bind v))))
  have g := (query h e a x).conj ((query h e b y).conj ((L.native_call i).apply x y z))
  have l := (SigmaOne.matrix (.mem a k)).conj ((SigmaOne.matrix (.mem b k)).conj g)
  exact ((c.native.apply k p (.param (Eval.tag h (i.val + 1)))).conj
    ((c.native.apply p a b).conj l)).ex.ex.ex.ex.ex

theorem native_rules : Native3 Mem (L.rules h c) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have t := @Term.coord (Obj β) 3
  have k := t 1
  have z := t 2
  have a := ((c.native.apply k.lift .last (.param (Eval.tag h 0))).conj
    (L.native_load.apply .last z.lift)).ex
  have g := SigmaOne.finite_or (R := Mem) k
    (p := fun i (w : Fin 3 → Obj β) => L.invokes h c i (w 0) (w 1) (w 2)) (fun i => L.native_invokes h c i)
  exact (SigmaOne.matrix (Bounded.cut h c.bound k)).conj (a.disj g)

structure Listing (c : OrdinalCodes β μ) (L : Language β n)
    (E : Obj β → Obj β → Prop) : Prop where
  native : Native2 Mem E
  domain : ∀ k x, E k x → Cut μ k
  single : ∀ k x y, E k x → E k y → x = y
  leaf : ∀ i x, Cut μ i → L.load i x → ∃ k, E k x
  least : ∀ K : Set (Obj β), (∀ i x, Cut μ i → L.load i x → x ∈ K) →
    (∀ i a b y, a ∈ K → b ∈ K → L.call i a b y → y ∈ K) → ∀ k x, E k x → x ∈ K
  closed : ∀ i a b y, (∃ k, E k a) → (∃ k, E k b) → L.call i a b y → ∃ k, E k y

theorem unique {e : Obj β}
    (eq : ∀ k z, sectionOfCode h e (Eval.pair k z) ↔ L.rules h c e k z) :
    ∀ k x y, sectionOfCode h e (Eval.pair k x) → sectionOfCode h e (Eval.pair k y) → x = y := by
  intro k
  induction k using (InvImage.wf (fun k : Obj β => k.val.rank) wellFounded_lt).induction with
  | h k ih =>
    intro x y hx hy
    rcases ((eq k x).1 hx).2 with ⟨d, g, l⟩ | ⟨i, p, a, b, s, t, r, u, ma, mb, m, f, hx⟩
    · rcases ((eq k y).1 hy).2 with ⟨d', g', l'⟩ | ⟨j, _, _, _, _, _, v, _⟩
      · obtain ⟨rfl, _⟩ := c.unique _ _ _ _ _ g g'
        exact L.load_unique _ _ _ l l'
      · have bad := (Eval.tag_eq h).1 (c.unique _ _ _ _ _ g v).2
        omega
    · rcases ((eq k y).1 hy).2 with ⟨_, g', _⟩ | ⟨j, q, a', b', s', t', v, u', _, _, m', f', hy⟩
      · have bad := (Eval.tag_eq h).1 (c.unique _ _ _ _ _ r g').2
        omega
      · obtain ⟨rfl, tags⟩ := c.unique _ _ _ _ _ r v
        have ij : i = j := Fin.ext (Nat.succ.inj ((Eval.tag_eq h).1 tags))
        subst j
        obtain ⟨rfl, rfl⟩ := c.unique _ _ _ _ _ u u'
        have left : s = s' := ih a (ZFSet.rank_lt_of_mem ma) _ _ m m'
        have right : t = t' := ih b (ZFSet.rank_lt_of_mem mb) _ _ f f'
        subst s'
        subst t'
        exact L.call_unique _ _ _ _ _ hx hy

include c in
theorem tag_small (m : ℕ) : Cut μ (Eval.tag h m) :=
  (cut_point h _).2 ((natCast_lt_omega0 m).trans_le (omega0_le_of_isSuccLimit c.limit))

include h in
theorem listing : ∃ E, Listing c L E := by
  obtain ⟨e, eq⟩ := binary_fixed h (L.native_rules h c)
  let E := fun k z => sectionOfCode h e (Eval.pair k z)
  have dom : ∀ k x, E k x → Cut μ k := fun k x u => ((eq k x).1 u).1
  refine ⟨E, query h (.param e) (.coord 0) (.coord 1), dom, L.unique h c eq, ?_, ?_, ?_⟩
  · intro i x hi g
    obtain ⟨k, ck, r, _⟩ := c.pack _ _ hi (tag_small h c 0)
    exact ⟨k, (eq k x).2 ⟨ck, .inl ⟨i, r, g⟩⟩⟩
  · intro K leaf step k
    induction k using (InvImage.wf (fun k : Obj β => k.val.rank) wellFounded_lt).induction with
    | h k ih =>
      intro z u
      rcases ((eq k z).1 u).2 with ⟨d, r, l⟩ | ⟨i, p, a, b, s, t, _, _, ma, mb, m, f, q⟩
      · exact leaf _ _ (c.first k d _ (dom _ _ u) r) l
      · exact step i s t z (ih a (ZFSet.rank_lt_of_mem ma) s m)
          (ih b (ZFSet.rank_lt_of_mem mb) t f) q
  · rintro i s t z ⟨a, ea⟩ ⟨b, eb⟩ q
    obtain ⟨p, cp, u, left, right, _⟩ := c.pack _ _ (dom _ _ ea) (dom _ _ eb)
    obtain ⟨k, ck, r, _, _, less⟩ := c.pack _ _ cp (tag_small h c (i.val + 1))
    have ne : (Eval.tag h (i.val + 1)).val ≠ ∅ := by
      intro bad
      have tt : Eval.tag h (i.val + 1) = Eval.tag h 0 := Subtype.ext (by
        change ((↑(i.val + 1) : Ordinal.{u}).toZFSet) = (↑(0 : ℕ) : Ordinal.{u}).toZFSet
        rw [Nat.cast_zero, toZFSet_zero]
        exact bad)
      exact Nat.succ_ne_zero _ ((Eval.tag_eq h).1 tt)
    have pk := less ne
    have lt (x : Obj β) (cx : Cut μ x) (sub : ∀ z, Mem z x → Mem z p) : Mem x k := by
      obtain ⟨i, hi, rfl⟩ := (cut_iff h c.bound x).1 cx
      obtain ⟨j, hj, rfl⟩ := (cut_iff h c.bound p).1 cp
      obtain ⟨l, hl, rfl⟩ := (cut_iff h c.bound k).1 ck
      apply (point_mem h _ _).2
      have ij : i ≤ j := by
        by_contra! bad
        have m := sub (point h (hj.trans_le c.bound)) ((point_mem h _ _).2 bad)
        exact (lt_irrefl j) ((point_mem h _ _).1 m)
      exact ij.trans_lt ((point_mem h _ _).1 pk)
    exact ⟨k, (eq k z).2 ⟨ck, .inr ⟨i, p, a, b, s, t, r, u,
      lt a (dom _ _ ea) left, lt b (dom _ _ eb) right, ea, eb, q⟩⟩⟩

end Language
end OrdinalRecursion
