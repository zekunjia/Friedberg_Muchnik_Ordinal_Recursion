module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Collection
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Columns
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Zero

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u

variable {β : Ordinal.{u}} {A R : Obj β → Prop} {X : Bool → Obj β → Prop}

theorem zero_of_collected_trace (h : IsSuccLimit β) (t : NativeTrace R)
    (c : ∀ P T, TraceOf R P T → LocalCollection.Collects T)
    (part : Partition R X) (i : Bool) : SameDegree (X i) (fun _ => False) := by
  apply (degree_zero_iff h).2
  have p : Native1 Mem (fun P => TraceOf R P P ∧ ∀ x, Mem x P → X i x) :=
    bounded_forall_on h (t.native.apply (.coord 0) (.coord 0))
      (fun w => c (w 0) (w 0)) (.coord 0) ((part.native i).apply .last)
  have n : Native1 Mem (fun N => ∃ T, TraceOf R N T ∧ ∀ x, Mem x T → X (!i) x) :=
    (bounded_forall_on h (t.native.apply (Term.coord 0).lift .last)
      (fun w => c (w.1 0) w.2) .last ((part.native (!i)).apply .last)).ex
  refine ((p.apply (.coord 0)).conj (n.apply (.coord 1))).congr ?_
  intro w
  constructor
  · rintro ⟨⟨_, a⟩, T, m, b⟩
    exact ⟨a, fun x hx y => part.excludes i y (b _ ((m x).2 ⟨hx, part.subset i y⟩))⟩
  · rintro ⟨a, b⟩
    obtain ⟨T, m⟩ := t.total (w 1)
    refine ⟨⟨fun x => ⟨fun hx => ⟨hx, part.subset i (a x hx)⟩, And.left⟩, a⟩, T, m, ?_⟩
    intro x hx
    obtain ⟨e, r⟩ := (m x).1 hx
    exact part.other i r (b x e)

namespace Sparse

variable {F V : Obj β → Obj β → Prop}

def UnboundedIn (A : Obj β → Prop) : Prop := ∀ P, ∃ x, A x ∧ ¬ Mem x P

def Image (F : Obj β → Obj β → Prop) (x : Obj β) : Prop := ∃ i, F i x

structure Listing (h : IsSuccLimit β) (V F : Obj β → Obj β → Prop) : Prop where
  levels : Exhaustion h V
  native : Native2 Mem F
  domain : ∀ i x, F i x → Cut (sigmaOneCof β) i
  total : TotalOn (sigmaOneCof β) F
  outside : ∀ i x W, F i x → V i W → ¬ Mem x W

theorem listing (h : IsSuccLimit β) (a : Native1 Mem A) (u : UnboundedIn A) :
    ∃ V F, Listing h V F ∧ ∀ x, Image F x → A x := by
  obtain ⟨V, v⟩ := native_exhaustion h
  let E := fun i x => A x ∧ ∃ W, V i W ∧ ¬ Mem x W
  have m : Native2 Mem E := by
    have t := @Term.coord (Obj β) 2
    exact (a.apply (t 1)).conj
      ((v.native.apply (t 0).lift .last).conj (.matrix (.neg (.mem (t 1).lift .last)))).ex
  obtain ⟨F, nf, sub, tot⟩ := uniformization h E m
  refine ⟨V, F, ⟨v, nf, ?_, ?_, ?_⟩, ?_⟩
  · intro i x f
    obtain ⟨W, w, _⟩ := (sub i x f).2
    exact v.domain i W w
  · intro i d
    obtain ⟨W, w, _⟩ := v.total i d
    obtain ⟨x, ax, n⟩ := u W
    exact tot i ⟨x, ax, W, w, n⟩
  · intro i x W f w
    obtain ⟨B, b, n⟩ := (sub i x f).2
    exact (v.total i (v.domain i W w)).unique b w ▸ n
  · rintro x ⟨i, f⟩
    exact (sub i x f).1

variable {h : IsSuccLimit β} {P W D G T : Obj β}

theorem Listing.unbounded (l : Listing h V F) : UnboundedIn (Image F) := by
  intro P
  obtain ⟨i, W, w, m⟩ := l.levels.covers P
  obtain ⟨x, f, _⟩ := l.total _ (l.levels.domain _ _ w)
  exact ⟨x, ⟨i, f⟩, fun hx => l.outside i x W f w ((l.levels.transitive i W w).mem_trans hx m)⟩

theorem Listing.before (l : Listing h V F) (v : V D W) (m : Mem P W)
    {i x : Obj β} (f : F i x) (hx : Mem x P) : Mem i D := by
  have d := l.levels.domain D W v
  have e := l.domain i x f
  obtain ⟨a, ha, rfl⟩ := (cut_iff h (sigmaOneCof_le h) _).1 d
  obtain ⟨b, hb, rfl⟩ := (cut_iff h (sigmaOneCof_le h) _).1 e
  have r : Mem x W := (l.levels.transitive _ _ v).mem_trans hx m
  rcases lt_trichotomy b a with t | rfl | t
  · exact (point_mem h _ _).2 t
  · exact (l.outside _ _ _ f v r).elim
  · obtain ⟨Z, z, _⟩ := l.levels.total _ e
    exact (l.outside _ _ _ f z
      (l.levels.increasing _ _ _ _ v z ((point_mem h _ _).2 t) r)).elim

def Occurs (D G x : Obj β) : Prop := ∃ i, Mem i D ∧ RowAt G i x

theorem row_iff (g : ExactGraph F D G) {i x : Obj β} :
    RowAt G i x ↔ Mem i D ∧ F i x := by
  rw [RowAt, g]
  constructor
  · rintro ⟨k, hk, y, f, eq⟩
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.1 eq
    exact ⟨hk, f⟩
  · exact fun ⟨di, f⟩ => ⟨i, di, x, f, rfl⟩

theorem Listing.trace (l : Listing h V F) (v : V D W) (m : Mem P W) (g : ExactGraph F D G)
    {x : Obj β} (hx : Mem x P) : Image F x ↔ Occurs D G x := by
  constructor
  · rintro ⟨i, f⟩
    have hi := l.before v m f hx
    exact ⟨i, hi, (row_iff g).2 ⟨hi, f⟩⟩
  · rintro ⟨i, _, r⟩
    exact ⟨i, ((row_iff g).1 r).2⟩

def Prefix (V F : Obj β → Obj β → Prop) (P D G : Obj β) : Prop :=
  (∃ W, V D W ∧ Mem P W) ∧ Restricted (sigmaOneCof β) F D G

theorem Listing.prefix_exists (l : Listing h V F) (P : Obj β) :
    ∃ D G, Prefix V F P D G := by
  obtain ⟨D, W, v, m⟩ := l.levels.covers P
  have d := l.levels.domain _ _ v
  obtain ⟨G, g, _⟩ := restriction_total h l.native l.total
    (D := D) ⟨d, fun _ a => d.of_mem a⟩
  exact ⟨D, G, ⟨W, v, m⟩, g⟩

theorem Listing.prefix_native (l : Listing h V F) : Native3 Mem (Prefix V F) := by
  have t := @Term.coord (Obj β) 3
  have r := restriction_native h (sigmaOneCof_le h) l.native l.total
  exact ((l.levels.native.apply (t 1).lift .last).conj (.matrix (.mem (t 0).lift .last))).ex.conj
    (r.apply (t 1) (t 2))

def Matches (P D G T : Obj β) : Prop :=
  Included T P ∧ ∀ x, Mem x P → (Mem x T ↔ Occurs D G x)

theorem matches_bounded {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {p d g t : Γ → Obj β}
    (a : Term v p) (b : Term v d) (c : Term v g) (e : Term v t) :
    Bounded Mem v (fun w => Matches (p w) (d w) (g w) (t w)) := by
  have x := Term.last (v := v)
  have m := b.lift.simple.bex (Bounded.rowAt c.lift.lift .last x.lift)
  exact (bounded_included e.simple a.simple).conj
    (.ball a (Pairing.bounded_equiv (.mem .last e.lift) m))

theorem Listing.matches_iff (l : Listing h V F) (p : Prefix V F P D G) :
    Matches P D G T ↔ TraceOf (Image F) P T := by
  obtain ⟨⟨W, v, m⟩, _, g⟩ := p
  constructor
  · rintro ⟨inc, eq⟩ x
    constructor
    · intro t
      have hx := inc x t
      exact ⟨hx, (l.trace v m g hx).2 ((eq x hx).1 t)⟩
    · rintro ⟨hx, f⟩
      exact (eq x hx).2 ((l.trace v m g hx).1 f)
  · intro t
    refine ⟨fun x hx => ((t x).1 hx).1, fun x hx => ?_⟩
    rw [t, and_iff_right hx, l.trace v m g hx]

theorem Listing.native_trace (l : Listing h V F) : NativeTrace (Image F) := by
  constructor
  · have a := @Term.coord (Obj β) 2
    have d := Term.last (v := coords (α := Obj β) 2)
    have t := l.prefix_native.apply (a 0).lift.lift d.lift .last
    have m := matches_bounded (a 0).lift.lift d.lift .last (a 1).lift.lift
    refine (t.conj (.matrix m)).ex.ex.congr ?_
    intro w
    constructor
    · rintro ⟨D, G, p, ok⟩
      exact (l.matches_iff p).1 ok
    · intro r
      obtain ⟨D, G, p⟩ := l.prefix_exists (w 0)
      exact ⟨D, G, p, (l.matches_iff p).2 r⟩
  · intro P
    obtain ⟨D, G, p⟩ := l.prefix_exists P
    have b : Bounded Mem (coords 1) (fun w => Occurs D G (w 0)) :=
      (Term.param D).simple.bex (Bounded.rowAt (.param G) .last (Term.coord 0).lift)
    obtain ⟨T, t⟩ := Bounded.separate (p := Occurs D G) b P
    exact ⟨T, (l.matches_iff p).1 ⟨fun x hx => ((t x).1 hx).1,
      fun x hx => (t x).trans (and_iff_right hx)⟩⟩

theorem Listing.short (l : Listing h V F) (t : TraceOf (Image F) P T) : ShortSupport T := by
  by_cases m : ∃ x, Mem x T
  · obtain ⟨a, ha⟩ := m
    obtain ⟨D, G, z⟩ := l.prefix_exists P
    obtain ⟨inc, e⟩ := (l.matches_iff z).2 t
    obtain ⟨_, ⟨d, _⟩, g⟩ := z
    let R := fun i x => RowAt G i x ∨ (x = a ∧ ¬ ∃ y, Mem y T ∧ RowAt G i y)
    have r : Matrix R := by
      have i := @Term.coord (Obj β) 2 0
      have x := @Term.coord (Obj β) 2 1
      exact (Bounded.rowAt (.param G) i x).disj ((Bounded.eq x (.param a)).conj
        ((Term.param T).simple.bex (Bounded.rowAt (.param G) i.lift .last)).neg)
    let B : Obj β := ⟨ZFSet.prod D.val T.val, (S_rudClosed β).prod D.property T.property⟩
    let Q := fun z => ∃ i, Mem i D ∧ ∃ x, Mem x T ∧ z = Eval.pair i x ∧ R i x
    have b : Bounded Mem (coords 1) (fun w => Q (w 0)) := by
      have i := Term.last (v := coords (α := Obj β) 1)
      have z := @Term.coord (Obj β) 1 0
      have eq := z.lift.lift.simple.eq (Eval.simple_pair i.lift.simple Term.last.simple)
      exact (Term.param D).simple.bex ((Term.param T).simple.bex
        (eq.conj (r.apply i.lift.simple Term.last.simple)))
    obtain ⟨J, j⟩ := Bounded.separate (p := Q) b B
    have entry (i x) : RowAt J i x ↔ Mem i D ∧ Mem x T ∧ R i x := by
      rw [RowAt, j]
      constructor
      · rintro ⟨_, k, hk, y, hy, eq, a⟩
        obtain ⟨rfl, rfl⟩ := Eval.pair_eq.1 eq
        exact ⟨hk, hy, a⟩
      · exact fun ⟨hi, hx, a⟩ =>
          ⟨ZFSet.pair_mem_prod.2 ⟨hi, hx⟩, i, hi, x, hx, rfl, a⟩
    refine ⟨D, J, d, ?_, ?_, ?_⟩
    · intro i hi
      by_cases y : ∃ x, Mem x T ∧ RowAt G i x
      · obtain ⟨x, hx, row⟩ := y
        exact ⟨x, hx, (entry i x).2 ⟨hi, hx, .inl row⟩⟩
      · exact ⟨a, ha, (entry i a).2 ⟨hi, ha, .inr ⟨rfl, y⟩⟩⟩
    · intro i hi x hx y hy jx jy
      rcases ((entry i x).1 jx).2.2 with ax | ⟨rfl, no⟩ <;>
        rcases ((entry i y).1 jy).2.2 with ay | ⟨rfl, ny⟩
      · exact (l.total i (d.of_mem hi)).unique ((row_iff g).1 ax).2 ((row_iff g).1 ay).2
      · exact (ny ⟨x, hx, ax⟩).elim
      · exact (no ⟨y, hy, ay⟩).elim
      · rfl
    · intro y hy
      obtain ⟨i, hi, row⟩ := (e y (inc y hy)).1 hy
      exact ⟨i, hi, (entry i y).2 ⟨hi, hy, .inl row⟩⟩
  · exact short_empty h (fun x hx => m ⟨x, hx⟩)

end Sparse

/-- A β-r.e. set contained in no member of the level has a subset with this
same property, a total β-r.e. trace operation, and only degree-zero pieces in
any partition into two β-r.e. sets. -/
theorem exists_unbounded_zero_region (h : IsSuccLimit β) (n : Native1 Mem A)
    (u : ∀ P, ∃ x, A x ∧ ¬ Mem x P) :
    ∃ R, (∀ x, R x → A x) ∧ (∀ P, ∃ x, R x ∧ ¬ Mem x P) ∧ NativeTrace R ∧
      (∀ P T, TraceOf R P T → ShortSupport T) ∧
      ∀ X, Partition R X → ∀ i, SameDegree (X i) (fun _ => False) := by
  obtain ⟨_, _, l, sub⟩ := Sparse.listing h n u
  exact ⟨_, sub, l.unbounded, l.native_trace, fun _ _ t => l.short t,
    fun _ p i => zero_of_collected_trace h l.native_trace
      (fun _ _ t _ a => (l.short t).collect h a) p i⟩

end OrdinalRecursion.Splitting
