module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Grid

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Eval Pairing

universe u
variable {β : Ordinal.{u}} {A D Y : Obj β → Prop} {P I : Obj β}

structure RichRanks (P I : Obj β) (S : Obj β → Prop) : Prop where
  native : Native1 Mem S
  single : ∀ G H i k x, S G → S H → Mem i I → Mem k I → Mem x P →
    RowAt G i x → RowAt H k x → i = k
  total : ∀ x, Mem x P → ∃ G i, S G ∧ Mem i I ∧ RowAt G i x
  rich : ∀ b, Mem b I → ∃ G, S G ∧ ∀ i, Mem i b → ∃ x, Mem x P ∧ RowAt G i x

namespace RichRanks

variable {S : Obj β → Prop} {G H W V : Obj β} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {g w z : Γ → Obj β}

def Lift (P I : Obj β) (S Y : Obj β → Prop) (x : Obj β) :=
  Mem x P ∧ ∃ G i, S G ∧ Mem i I ∧ RowAt G i x ∧ Y i

theorem native_lift (s : RichRanks P I S) (y : Native1 Mem Y) :
    Native1 Mem (Lift P I S Y) := by
  have x := @Term.coord (Obj β) 1 0
  have a := Term.last (v := coords (α := Obj β) 1)
  exact (SigmaOne.matrix (.mem x (.param _))).conj
    (((s.native.apply a.lift).conj ((SigmaOne.matrix (.mem .last (.param I))).conj
      ((SigmaOne.matrix (.rowAt a.lift .last x.lift.lift)).conj (y.apply .last)))).ex.ex)

theorem negative_lift (s : RichRanks P I S) (n : Native1 Mem (fun x => ¬ Y x)) :
    Native1 Mem (fun x => ¬ Lift P I S Y x) := by
  let _ : Nonempty (Obj β) := ⟨P⟩
  apply ((SigmaOne.matrix (Bounded.mem (R := Mem) (.coord 0) (.param P)).neg).disj
    (s.native_lift n)).congr
  intro w
  constructor
  · rintro (off | ⟨m, G, i, a, b, r, p⟩) ⟨m', H, k, c, d, t, q⟩
    · exact off m'
    · obtain rfl := s.single _ _ _ _ _ a c b d m r t
      exact p q
  · intro no
    by_cases m : Mem (w 0) P
    · obtain ⟨G, i, a, b, r⟩ := s.total _ m
      exact .inr ⟨m, G, i, a, b, r, fun p => no ⟨m, G, i, a, b, r, p⟩⟩
    · exact .inl m

def Copies (P I G W V : Obj β) :=
  Included W I ∧ (∀ i, Mem i W → ∃ x, Mem x P ∧ RowAt G i x) ∧
    (∀ x, Mem x V ↔ Mem x P ∧ ∃ i, Mem i W ∧ RowAt G i x)

theorem bounded_copies (P I : Obj β) (a : Term v g) (b : Term v w) (c : Term v z) :
    Bounded Mem v (fun u => Copies P I (g u) (w u) (z u)) := by
  have x := Term.last (v := v)
  have f := (Term.param P).simple.bex (Bounded.rowAt a.lift.lift x.lift .last)
  have e := b.lift.simple.bex (Bounded.rowAt a.lift.lift .last x.lift)
  have d := ((Bounded.mem (R := Mem) x (.param P)).conj e)
  have k := (c.simple.ball d).conj ((Term.param P).simple.ball (e.implies (.mem .last c.lift)))
  refine (bounded_included b.simple (Term.param I).simple).conj ((b.simple.ball f).conj
    (k.congr ?_))
  intro w
  exact ⟨fun ⟨m, n⟩ x => ⟨m x, fun ⟨p, q⟩ => n x p q⟩,
    fun t => ⟨fun x => (t x).1, fun x p q => (t x).2 ⟨p, q⟩⟩⟩

theorem copies_exist (s : RichRanks P I S) (a : Included W I)
    (b : ∃ i, Mem i I ∧ Included W i) : ∃ G V, S G ∧ Copies P I G W V := by
  obtain ⟨i, hi, k⟩ := b
  obtain ⟨G, g, t⟩ := s.rich i hi
  have e := (Term.param W).simple.bex
    (Bounded.rowAt (.param G) .last (@Term.coord (Obj β) 1 0).lift)
  obtain ⟨V, v⟩ := e.separate (p := fun x => ∃ y, Mem y W ∧ RowAt G y x) P
  exact ⟨G, V, g, a, fun x m => t x (k x m), v⟩

theorem misses (s : RichRanks P I S) (a : S G) (c : Copies P I G W V) :
    negative Y W ↔ negative (Lift P I S Y) V := by
  constructor
  · rintro n x hx ⟨m, H, i, h, b, r, y⟩
    obtain ⟨_, k, d, t⟩ := (c.2.2 x).1 hx
    obtain rfl := s.single _ _ _ _ _ h a b (c.1 _ d) m r t
    exact n i d y
  · intro n i d y
    obtain ⟨x, m, t⟩ := c.2.1 i d
    exact n x ((c.2.2 x).2 ⟨m, i, d, t⟩) ⟨m, G, i, a, c.1 _ d, t, y⟩

end RichRanks

theorem bounded_grid_row (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (pp : projectum β < β) {i W : Obj β} (hi : Cut (projectum β) i)
    (a : Grid.Row (point h pp) (point h (l.trans pp)) (point h pp) (gridGraph h pp) i W) :
    Included W (point h pp) ∧ ∃ t, Cut (projectum β) t ∧ Included W t := by
  obtain ⟨j, hj, rfl⟩ := (cut_iff h pp.le i).1 hi
  have b := code_lt_projectum h hj l
  refine ⟨fun x m => ?_, _, (cut_point h (b.trans pp)).2 b, fun x m => ?_⟩
  · obtain ⟨k, v⟩ := (a x).1 m
    exact v.2.2.1
  · obtain ⟨k, _, c, d, r⟩ := (a x).1 m
    obtain ⟨s, hs, rfl⟩ := (cut_iff h (l.trans pp).le _).1 c
    obtain ⟨t, ht, rfl⟩ := (cut_iff h pp.le _).1 d
    have eq := ((grid_row h pp _ _ _).1 r).2
    exact (point_mem h _ _).2 (eq ▸ code_strictMono_right j hs)

theorem half_jump_ranks (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (pp : projectum β < β) (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x))
    (wk : Weak Mem (diagonal h) D) {S : Obj β → Prop} (s : RichRanks P (point h pp) S) :
    ∃ X, Partition (fun x => Mem x P) X ∧ ∀ i,
      Native1 Mem (fun x => ¬ X i x) ∧ SameDegree (X i) D := by
  obtain ⟨j, nj, inj, cut⟩ := projectum_embedding h
  have r : Native1 Mem (Cover.RangeOn j (diagonal h)) :=
    (((diagonal_native h).apply .last).conj (nj.apply .last (Term.coord 0).lift)).ex
  obtain ⟨R, nr, mr, e⟩ := stage_decision h r
  let Q := point h pp
  let C := point h (l.trans pp)
  let G := gridGraph h pp
  have g := fixed_grid_injection h (projectum_mCardinal h pp) le_rfl l.le
  let B := Grid.Selected Q C Q G R
  let Y := RichRanks.Lift P Q S B
  have b : Native1 Mem Y := s.native_lift (Grid.selected_native Q C Q G nr)
  have nb : Native1 Mem (fun x => ¬ Y x) := s.negative_lift (Grid.selected_negative g mr)
  apply Grid.reserve_partition h n m wk b nb (fun _ t => t.1)

  let T := fun x V => ∃ i W H, j x = i ∧ Grid.Row Q C Q G i W ∧ S H ∧
    RichRanks.Copies P Q H W V
  have t : Native2 Mem T := by
    have c (k : Fin 2) := (@Term.coord (Obj β) 2 k).lift.lift.lift
    have i := (Term.last (v := coords (α := Obj β) 2)).lift.lift
    have w := (Term.last (v := Bind (coords (α := Obj β) 2))).lift
    have a := (Grid.row_matrix Q C Q G).apply i.simple w.simple
    have f := RichRanks.bounded_copies P Q .last w (c 1)
    exact ((nj.apply (c 0) i).conj ((SigmaOne.matrix a).conj
      ((s.native.apply .last).conj (.matrix f)))).ex.ex.ex
  apply Grid.reserve_degree h n m wk b nb t (fun x => by
    obtain ⟨W, w⟩ := Grid.row_exists Q C Q G (j x)
    have bd := bounded_grid_row h l pp (cut x) w
    obtain ⟨H, V, v, c⟩ := s.copies_exist bd.1 bd.2
    exact ⟨V, _, W, H, rfl, w, v, c⟩)
  rintro x V ⟨_, W, H, rfl, w, v, c⟩
  have a : diagonal h x ↔ Cover.RangeOn j (diagonal h) (j x) :=
    ⟨fun u => ⟨x, u, rfl⟩, fun ⟨y, hy, eq⟩ => inj eq ▸ hy⟩
  have k : diagonal h x ↔ Cover.Hits B W :=
    a.trans ((e _).trans (Grid.row_hit (R := R) g (cut _) w).symm)
  have z : ¬ diagonal h x ↔ negative B W :=
    k.not.trans ⟨fun t y hy z => t ⟨y, hy, z⟩, fun t ⟨y, hy, z⟩ => t y hy z⟩
  exact z.trans (s.misses v c)

end OrdinalRecursion.Splitting
