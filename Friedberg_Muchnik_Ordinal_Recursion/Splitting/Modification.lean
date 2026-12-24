module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Deletion
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Cover
public import Friedberg_Muchnik_Ordinal_Recursion.Cardinals.Products
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Positive

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Eval

universe u

variable {β : Ordinal.{u}} {A D Y B : Obj β → Prop} {P : Obj β}

theorem nativeTrace_mem (P : Obj β) : NativeTrace (fun x => Mem x P) := by
  have t := @Term.coord (Obj β) 2
  have e := (t 1).simple.eq (simple_restrictTo (t 0).simple (Term.param P).simple)
  refine ⟨(SigmaOne.matrix e).congr ?_, fun U => ⟨restrictTo U P, fun x => mem_restrictTo⟩⟩
  intro w
  constructor
  · intro a x
    rw [a, mem_restrictTo]
  · exact fun r => obj_ext fun x => (r x).trans mem_restrictTo.symm

theorem modification_degree (h : IsSuccLimit β) (e : SameDegree B D)
    (s : ∀ x, B x → Mem x P) (t : Strong Mem (fun x => Y x ∧ Mem x P) D) :
    SameDegree (fun x => (Y x ∧ ¬ Mem x P) ∨ B x) (join h D Y) := by
  let U := fun x => Y x ∧ ¬ Mem x P
  let V := fun x => U x ∨ B x
  have c := nativeTrace_mem P
  obtain ⟨d, y⟩ := (join_le_iff h).1 (Strong.refl _ (join h D Y))
  have r : Strong Mem U Y := c.complement.restrict
  have g : Strong Mem V (join h U B) :=
    c.complement.separate h (fun x m => m.2) (fun x m n => n (s x m))
  have l : Strong Mem V (join h D Y) :=
    g.trans ((join_le_iff h).2 ⟨r.trans y, e.1.trans d⟩)
  have a : (fun x => V x ∧ Mem x P) = B := by
    funext x
    exact propext ⟨fun m => m.1.resolve_left (fun u => u.2 m.2), fun b => ⟨.inr b, s x b⟩⟩
  have b : (fun x => V x ∧ ¬ Mem x P) = U := by
    funext x
    exact propext ⟨fun m => m.1.resolve_right (fun z => m.2 (s x z)), fun u => ⟨.inl u, u.2⟩⟩
  have dv := e.2.trans (show Strong Mem B V from a ▸ c.restrict (A := V))
  have uv : Strong Mem U V := b ▸ c.complement.restrict (A := V)
  have q := c.separate h (A := fun x => Y x ∧ Mem x P) (B := U)
    (fun x m => m.2) (fun x m => m.2)
  have eq : (fun x => (Y x ∧ Mem x P) ∨ U x) = Y := by
    funext x
    exact propext ⟨fun m => m.elim And.left And.left,
      fun z => (em (Mem x P)).imp (And.intro z) (And.intro z)⟩
  rw [eq] at q
  exact ⟨l, (join_le_iff h).2 ⟨dv, q.trans ((join_le_iff h).2 ⟨t.trans dv, uv⟩)⟩⟩

theorem partition_piece_le_half (h : IsSuccLimit β) (n : Native1 Mem D)
    (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D)
    (s : ∀ x, Mem x P → A x) {X : Bool → Obj β → Prop}
    (p : Partition A X) (i : Bool) : Strong Mem (fun x => X i x ∧ Mem x P) D := by
  let _ : Nonempty (Obj β) := ⟨P⟩
  have a : Native1 Mem (fun x => X i x ∧ Mem x P) :=
    SigmaOne.conj (p.native i) (.matrix (.mem (.coord 0) (.param P)))
  apply (strong_iff_strict_positive h n m wk a).2
  apply strict_positive
  have b := SigmaOne.disj (p.native (!i)) (.matrix (.neg (.mem (.coord 0) (.param P))))
  refine b.congr ?_
  intro w
  constructor
  · exact fun r q => r.elim (p.excludes i q.1) (fun z => z q.2)
  · intro r
    by_cases k : Mem (w 0) P
    · exact .inl (p.other i (s _ k) (fun y => r ⟨y, k⟩))
    · exact .inr k

namespace Grid

variable {Q C G : Obj β} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
    {e t y w : Γ → Obj β}

def Cell (Q C P G i k x : Obj β) : Prop :=
  Mem i Q ∧ Mem k C ∧ Mem x P ∧ RowAt G (pair i k) x

theorem cell_bounded (Q C P G : Obj β) (u : Term v e) (s : Term v t) (a : Term v y) :
    Bounded Mem v (fun z => Cell Q C P G (e z) (t z) (y z)) :=
  (Bounded.mem u (.param Q)).conj ((Bounded.mem s (.param C)).conj
    ((Bounded.mem a (.param P)).conj
      ((simple_pair (simple_pair u.simple s.simple) a.simple).mem (Term.param G).simple)))

theorem Cell.unique {i k j l x : Obj β} (g : InjectionTable (productObj Q C) P G)
    (a : Cell Q C P G i k x) (b : Cell Q C P G j l x) : i = j ∧ k = l :=
  pair_eq.1 ((g.2 _ (productObj_iff.2 ⟨i, k, rfl, a.1, a.2.1⟩)
    _ (productObj_iff.2 ⟨j, l, rfl, b.1, b.2.1⟩)
    x a.2.2.1 x b.2.2.1 a.2.2.2 b.2.2.2).2 rfl)

def Row (Q C P G i W : Obj β) : Prop :=
  ∀ x, Mem x W ↔ ∃ k, Cell Q C P G i k x

theorem row_matrix (Q C P G : Obj β) : Matrix (Row Q C P G) := by
  have i := @Term.coord (Obj β) 2 0
  have W := @Term.coord (Obj β) 2 1
  have x := Term.last (v := coords (α := Obj β) 2)
  have exists_t := (Term.param C).simple.bex (cell_bounded Q C P G i.lift.lift .last x.lift)
  have a := Bounded.ball W exists_t
  have b := Bounded.ball (Term.param P) (exists_t.implies (.mem .last W.lift))
  refine (a.conj b).congr ?_
  intro w
  constructor
  · rintro ⟨l, r⟩ z
    exact ⟨fun m => by obtain ⟨k, _, p⟩ := l z m; exact ⟨k, p⟩,
      fun ⟨k, p⟩ => r z p.2.2.1 ⟨k, p.2.1, p⟩⟩
  · intro a
    exact ⟨fun z m => by obtain ⟨k, p⟩ := (a z).1 m; exact ⟨k, p.2.1, p⟩,
      fun z _ ⟨k, _, p⟩ => (a z).2 ⟨k, p⟩⟩

theorem row_exists (Q C P G i : Obj β) : ∃ W, Row Q C P G i W := by
  have x := @Term.coord (Obj β) 1 0
  have t := (Term.param C).simple.bex (cell_bounded Q C P G (.param i) .last x.lift)
  obtain ⟨W, w⟩ := Bounded.separate (p := fun z => ∃ k, Mem k C ∧ Cell Q C P G i k z) t P
  refine ⟨W, fun x => ?_⟩
  rw [w]
  exact ⟨fun ⟨_, k, _, p⟩ => ⟨k, p⟩, fun ⟨k, p⟩ => ⟨p.2.2.1, k, p.2.1, p⟩⟩

variable {R : Obj β → Obj β → Prop}

def Selected (Q C P G : Obj β) (R : Obj β → Obj β → Prop) (x : Obj β) : Prop :=
  ∃ i k, Cell Q C P G i k x ∧ R i k

theorem selected_native (Q C P G : Obj β) (n : Native2 Mem R) :
    Native1 Mem (Selected Q C P G R) := by
  have x := @Term.coord (Obj β) 1 0
  have i := Term.last (v := coords (α := Obj β) 1)
  exact ((SigmaOne.matrix (cell_bounded Q C P G i.lift .last x.lift.lift)).conj
    (n.apply i.lift .last)).ex.ex

theorem selected_negative (g : InjectionTable (productObj Q C) P G)
    (m : Native2 Mem (fun i k => ¬ R i k)) :
    Native1 Mem (fun x => ¬ Selected Q C P G R x) := by
  let _ : Nonempty (Obj β) := ⟨P⟩
  have x := @Term.coord (Obj β) 1 0
  have i := Term.last (v := coords (α := Obj β) 1)
  have inc := (Term.param Q).simple.bex ((Term.param C).simple.bex
    (cell_bounded Q C P G i.lift .last x.lift.lift))
  refine ((SigmaOne.matrix inc.neg).disj (selected_native Q C P G m)).congr ?_
  intro z
  constructor
  · rintro (off | ⟨a, b, p, t⟩) ⟨j, k, q, r⟩
    · exact off ⟨j, q.1, k, q.2.1, q⟩
    · obtain ⟨rfl, rfl⟩ := p.unique g q
      exact t r
  · intro n
    by_cases e : ∃ j k, Cell Q C P G j k (z 0)
    · obtain ⟨j, k, q⟩ := e
      exact .inr ⟨j, k, q, fun u => n ⟨j, k, q, u⟩⟩
    · exact .inl (fun ⟨j, _, k, _, q⟩ => e ⟨j, k, q⟩)

theorem row_hit (g : InjectionTable (productObj Q C) P G) {i W : Obj β}
    (m : Mem i Q) (w : Row Q C P G i W) :
    Cover.Hits (Selected Q C P G R) W ↔ ∃ k, Mem k C ∧ R i k := by
  constructor
  · rintro ⟨x, hx, j, k, a, u⟩
    obtain ⟨s, b⟩ := (w x).1 hx
    obtain ⟨rfl, rfl⟩ := b.unique g a
    exact ⟨s, b.2.1, u⟩
  · rintro ⟨k, mk, r⟩
    obtain ⟨x, hx, y⟩ := g.1 _ (productObj_iff.2 ⟨i, k, rfl, m, mk⟩)
    have a : Cell Q C P G i k x := ⟨m, mk, hx, y⟩
    exact ⟨x, (w x).2 ⟨k, a⟩, i, k, a, r⟩

end Grid

theorem stage_decision (h : IsSuccLimit β) {Z : Obj β → Prop} (n : Native1 Mem Z) :
    ∃ R, Native2 Mem R ∧ Native2 Mem (fun i k => ¬ R i k) ∧
      ∀ x, Z x ↔ ∃ k, Cut (sigmaOneCof β) k ∧ R x k := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have a : Native2 Mem (fun _ x => Z x) := n.apply (.coord 1)
  obtain ⟨F, f⟩ := native_stages h a
  let z := (ops h).empty
  let R := fun x k => ∃ U, F z k U ∧ Mem x U
  have t := @Term.coord (Obj β) 2
  have v := f.native.apply (.param z) (t 1).lift .last
  have p := Bounded.mem (R := Mem) (t 0).lift Term.last
  refine ⟨R, (v.conj (.matrix p)).ex, ?_, ?_⟩
  · have o := (Bounded.cut h (sigmaOneCof_le h) (t 1)).neg
    refine ((SigmaOne.matrix o).disj (v.conj (.matrix p.neg)).ex).congr ?_
    intro w
    constructor
    · rintro (off | ⟨T, u, b⟩) ⟨U, a, m⟩
      · exact off (f.domain _ _ _ a)
      · exact b ((f.total z _ (f.domain _ _ _ a)).unique a u ▸ m)
    · intro b
      by_cases c : Cut (sigmaOneCof β) (w 1)
      · obtain ⟨U, u, _⟩ := f.total z _ c
        exact .inr ⟨U, u, fun m => b ⟨U, u, m⟩⟩
      · exact .inl c
  · intro x
    refine (f.exact_union z x).trans ?_
    exact ⟨fun ⟨k, U, u, m⟩ => ⟨k, f.domain _ _ _ u, U, u, m⟩,
      fun ⟨k, _, u⟩ => ⟨k, u⟩⟩

namespace Grid

variable {T : Obj β → Obj β → Prop}

theorem reserve_degree (h : IsSuccLimit β) (n : Native1 Mem D)
    (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D)
    (b : Native1 Mem B) (nb : Native1 Mem (fun x => ¬ B x)) (t : Native2 Mem T)
    (r : ∀ x, ∃ W, T x W) (g : ∀ x W, T x W → (¬ diagonal h x ↔ negative B W)) :
    SameDegree B D := by
  have u := (strong_iff_strict_positive h n m wk b).2 (strict_positive nb)
  have p : Test Mem (diagonal h) B :=
    ⟨fun x _ _ => diagonal h x, (diagonal_native h).apply (.coord 0),
      fun _ => ⟨fun a => ⟨(ops h).empty, (ops h).empty, a,
        fun x hx => ((ops h).empty_spec x hx).elim,
        fun x hx => ((ops h).empty_spec x hx).elim⟩, fun ⟨_, _, a, _⟩ => a⟩⟩
  have q : Test Mem (fun x => ¬ diagonal h x) B := by
    refine ⟨fun x _ W => T x W, t.apply (.coord 0) (.coord 2), fun x => ?_⟩
    constructor
    · intro a
      obtain ⟨W, w⟩ := r x
      exact ⟨(ops h).empty, W, w, fun y e => ((ops h).empty_spec y e).elim, (g x W w).1 a⟩
    · exact fun ⟨_, W, w, _, e⟩ => (g x W w).2 e
  exact ⟨u, (strong_iff_strict_positive h b nb ⟨p, q⟩ n).2 (strict_positive m)⟩

theorem complementary_degree (s : ∀ x, B x → Mem x P) :
    Strong Mem B (fun x => Mem x P ∧ ¬ B x) := by
  refine ⟨fun U V W Z => Included U P ∧ W = restrictTo V P ∧ Z = U, ?_, ?_⟩
  · have t := @Term.coord (Obj β) 4
    have p := (Term.param (v := coords 4) P).simple
    exact .matrix ((bounded_included (t 0).simple p).conj
      (((t 2).simple.eq (simple_restrictTo (t 1).simple p)).conj (.eq (t 3) (t 0))))
  · intro U V
    constructor
    · rintro ⟨u, v⟩
      refine ⟨_, _, ⟨fun x m => s _ (u x m), rfl, rfl⟩, ?_, ?_⟩
      · intro x m
        obtain ⟨l, r⟩ := mem_restrictTo.1 m
        exact ⟨r, v x l⟩
      · exact fun x m a => a.2 (u x m)
    · rintro ⟨_, _, ⟨i, rfl, rfl⟩, a, b⟩
      exact ⟨fun x m => not_not.mp (fun z => b _ m ⟨i x m, z⟩),
        fun x m y => (a _ (mem_restrictTo.2 ⟨m, s _ y⟩)).2 y⟩

theorem reserve_partition (h : IsSuccLimit β) (n : Native1 Mem D)
    (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D)
    (b : Native1 Mem B) (nb : Native1 Mem (fun x => ¬ B x)) (s : ∀ x, B x → Mem x P)
    (e : SameDegree B D) :
    ∃ X, Partition (fun x => Mem x P) X ∧ ∀ i,
      Native1 Mem (fun x => ¬ X i x) ∧ SameDegree (X i) D := by
  let _ : Nonempty (Obj β) := ⟨P⟩
  let Z := fun x => Mem x P ∧ ¬ B x
  have nz : Native1 Mem Z := (SigmaOne.matrix (.mem (.coord 0) (.param P))).conj nb
  have cz : Native1 Mem (fun x => ¬ Z x) := by
    refine ((SigmaOne.matrix (Bounded.mem (R := Mem) (.coord 0) (.param P)).neg).disj b).congr ?_
    intro w
    simp only [Z, not_and_or, not_not]
  let X := fun i : Bool => if i then Z else B
  refine ⟨X, ⟨?_, ?_, fun _ y z => z.2 y⟩, ?_⟩
  · intro i
    cases i
    · exact b
    · exact nz
  · intro x
    by_cases hx : B x
    · exact ⟨fun _ => .inl hx, fun _ => s x hx⟩
    · exact ⟨fun p => .inr ⟨p, hx⟩, fun a => (a.resolve_left hx).1⟩
  · intro i
    cases i
    · exact ⟨nb, e⟩
    · exact ⟨cz, (strong_iff_strict_positive h n m wk nz).2 (strict_positive cz),
        e.2.trans (complementary_degree s)⟩

end Grid

theorem half_jump_grid (h : IsSuccLimit β) (hc : sigmaOneCof β < β) (hp : projectum β < β)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D)
    {G : Obj β} (g : InjectionTable (productObj (point h hp) (point h hc)) P G) :
    ∃ X, Partition (fun x => Mem x P) X ∧ ∀ i,
      Native1 Mem (fun x => ¬ X i x) ∧ SameDegree (X i) D := by
  obtain ⟨j, nj, inj, cut⟩ := projectum_embedding h
  have r : Native1 Mem (Cover.RangeOn j (diagonal h)) :=
    (((diagonal_native h).apply .last).conj (nj.apply .last (Term.coord 0).lift)).ex
  obtain ⟨R, nr, mr, e⟩ := stage_decision h r
  let Q := point h hp
  let C := point h hc
  let B := Grid.Selected Q C P G R
  have b : Native1 Mem B := Grid.selected_native Q C P G nr
  have nb : Native1 Mem (fun x => ¬ B x) := Grid.selected_negative g mr
  apply Grid.reserve_partition h n m wk b nb (fun _ ⟨_, _, a, _⟩ => a.2.2.1)
  let T := fun x W => ∃ i, j x = i ∧ Grid.Row Q C P G i W
  have t : Native2 Mem T := by
    have c := @Term.coord (Obj β) 2
    exact ((nj.apply (c 0).lift .last).conj
      (.matrix ((Grid.row_matrix Q C P G).apply Term.last.simple (c 1).lift.simple))).ex
  apply Grid.reserve_degree h n m wk b nb t (fun x => by
    obtain ⟨W, w⟩ := Grid.row_exists Q C P G (j x)
    exact ⟨W, j x, rfl, w⟩)
  rintro x W ⟨_, rfl, w⟩
  have a : diagonal h x ↔ Cover.RangeOn j (diagonal h) (j x) :=
    ⟨fun u => ⟨x, u, rfl⟩, fun ⟨y, hy, eq⟩ => inj eq ▸ hy⟩
  have k : diagonal h x ↔ Cover.Hits B W :=
    a.trans ((e _).trans (Grid.row_hit (R := R) g (cut _) w).symm)
  exact k.not.trans ⟨fun t y hy z => t ⟨y, hy, z⟩, fun t ⟨y, hy, z⟩ => t y hy z⟩

/-- If an internal subset of the source contains an internal copy of
β∗ × cf_Σ₁(β), a single recursive partition of that subset adds the half-jump
to the degree of each piece of every β-r.e. partition of the source. -/
theorem modify_on_grid (h : IsSuccLimit β) (hc : sigmaOneCof β < β) (hp : projectum β < β)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D)
    {G : Obj β} (g : InjectionTable (productObj (point h hp) (point h hc)) P G)
    (s : ∀ x, Mem x P → A x) :
    ∃ R, Partition (fun x => Mem x P) R ∧
      (∀ i, Native1 Mem (fun x => ¬ R i x) ∧ SameDegree (R i) D) ∧
      ∀ X, Partition A X →
        ∀ i, SameDegree (fun x => (X i x ∧ ¬ Mem x P) ∨ R i x) (join h D (X i)) := by
  obtain ⟨R, q, e⟩ := half_jump_grid h hc hp n m wk g
  exact ⟨R, q, e, fun _ p i => modification_degree h (e i).2 (fun _ => q.subset i)
    (partition_piece_le_half h n m wk s p i)⟩

end OrdinalRecursion.Splitting
