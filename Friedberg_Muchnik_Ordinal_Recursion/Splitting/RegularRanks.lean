module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.CardinalEnumeration
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.BoundedCodes
public import Friedberg_Muchnik_Ordinal_Recursion.Addresses.Sections
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Grid

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Eval

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    {X D : Obj β → Prop} {N U : Obj β → Obj β → Prop} {P L Y : Obj β}

namespace Matched

def Exposed (P L k : Obj β) := ∃ x, Mem x P ∧ RowAt L k x

def Bound (P L B : Obj β) :=
  Cut (projectum β) B ∧ ∀ k, Cut (projectum β) k → Exposed P L k → Mem k B

def FirstBound (P L B : Obj β) := Bound P L B ∧ ∀ b, Mem b B → ¬ Bound P L b

theorem FirstBound.unique {B C : Obj β} (a : FirstBound P L B) (b : FirstBound P L C) :
    B = C := by
  rcases Tame.compare a.1.1 b.1.1 with m | m | m
  · exact (b.2 _ m a.1).elim
  · exact m
  · exact (a.2 _ m b.1).elim

theorem firstBound_of_exists (e : ∃ B, Bound P L B) : ∃ B, FirstBound P L B := by
  obtain ⟨B, a, m⟩ :=
    (InvImage.wf (fun i : Obj β => i.val) ZFSet.mem_wf).has_min {i | Bound P L i} e
  exact ⟨B, a, fun x hx q => m x q hx⟩

include h l in
theorem bounded_bound {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {f g : Γ → Obj β}
    (P : Obj β) (a : Term v f) (b : Term v g) :
    Bounded Mem v (fun w => Bound P (f w) (g w)) := by
  let k := Term.last (v := v)
  have t := (Term.param P).simple.bex (Bounded.rowAt a.lift.lift k.lift .last)
  exact (Bounded.cut h (projectum_le h) b).conj
    ((Term.param (point h (proper h l))).simple.ball (t.implies (.mem k b.lift)))

include h l in
theorem bound_of_stage (hd : projectumCof β = projectum β) (n : Presentation N)
    (z : ∀ k x, RowAt L k x → N k x)
    (no : ¬ ∃ G, InjectionTable (point h (proper h l)) P G) : ∃ B, Bound P L B := by
  let Q := point h (proper h l)
  have e := (Term.param Q).simple.bex
    (Bounded.rowAt (.param L) .last (@Term.coord (Obj β) 1 0).lift)
  obtain ⟨T, t⟩ := e.separate (p := fun x => ∃ k, Mem k Q ∧ RowAt L k x) P
  obtain ⟨G, g⟩ := inverse_rows L
  have j : InjectionTable T Q G := by
    constructor
    · intro x m
      obtain ⟨_, i, hi, k⟩ := (t _).1 m
      exact ⟨i, hi, (g _ _).2 k⟩
    · intro x _ y _ i _ k _ a b
      have u := z _ _ ((g _ _).1 a)
      have v := z _ _ ((g _ _).1 b)
      exact ⟨by rintro rfl; exact (n.inverse x).unique u v,
        by rintro rfl; exact n.list.single _ _ _ u v⟩
  have nt : ¬ ∃ G, InjectionTable Q T G := by
    rintro ⟨I, i⟩
    let R := fun k x => Mem k Q ∧ Mem x T ∧ RowAt I k x
    have m : Matrix R := .conj (.mem (.coord 0) (.param _))
      (.conj (.mem (.coord 1) (.param _)) (.rowAt (.param I) (.coord 0) (.coord 1)))
    obtain ⟨H, _, f⟩ := internal_relation (E := R) (X := Q) (Y := P) m
      (fun _ _ z => ⟨z.1, ((t _).1 z.2.1).1⟩)
    refine no ⟨H, ?_, ?_⟩
    · intro k hk
      obtain ⟨x, hx, u⟩ := i.1 k hk
      exact ⟨x, ((t _).1 hx).1, (f _ _).2 ⟨hk, hx, u⟩⟩
    · intro k hk a ha x _ y _ p q
      obtain ⟨_, hx, u⟩ := (f _ _).1 p
      obtain ⟨_, hy, v⟩ := (f _ _).1 q
      exact i.2 k hk a ha x hx y hy u v
  have pp := proper h l
  obtain ⟨M, B, c, b⟩ := (injection_comparison h pp pp (projectum_limit h)
    (projectum_relationBound h pp) j).resolve_right nt
  obtain ⟨δ, d, rfl⟩ := (cut_iff h pp.le M).1 c
  let R := fun i k => ∃ x, Mem x T ∧ RowAt B x i ∧ RowAt L k x
  have u : Native2 Mem R := .matrix ((Term.param T).simple.bex
    ((Bounded.rowAt (.param B) .last (Term.coord 0).lift).conj
      (.rowAt (.param L) (Term.coord 1).lift .last)))
  have one (i k k') (ci : Cut δ i) (_ : Cut (projectum β) k) (_ : Cut (projectum β) k')
      (r : R i k) (r' : R i k') : k = k' := by
    obtain ⟨x, mx, y, a⟩ := r
    obtain ⟨x', mx', y', a'⟩ := r'
    obtain rfl := (b.2 x mx x' mx' i ci i ci y y').2 rfl
    exact (n.inverse x).unique (z _ _ a) (z _ _ a')
  obtain ⟨η, w, v⟩ := regular_partial_bound h hd d u one
  refine ⟨point h (w.trans pp), (cut_point h _).2 w, ?_⟩
  rintro k ck ⟨x, m, r⟩
  have mx := (t x).2 ⟨m, k, ck, r⟩
  obtain ⟨i, hi, a⟩ := b.1 x mx
  exact v _ _ hi ck ⟨x, mx, a, r⟩

include h l in
theorem bounded_of_no_injection (hd : projectumCof β = projectum β) (n : Presentation N)
    (no : ¬ ∃ G, InjectionTable (point h (proper h l)) P G) : BoundedCodes N P := by
  obtain ⟨U, u⟩ := Tame.stages h n.native.pack_pairs
  let R := fun s B => ∃ A, U s A ∧ FirstBound P A B
  have nr : Native2 Mem R := by
    have c := @Term.coord (Obj β) 2
    have a := Term.last (v := coords (α := Obj β) 2)
    have f := (bounded_bound h l P a (c 1).lift).conj
      (.ball (c 1).lift (bounded_bound h l P a.lift .last).neg)
    exact ((u.native.apply (c 0).lift a).conj (.matrix f)).ex
  have one (s B C) (cs : Cut (sigmaOneCof β) s) (_ : Cut (projectum β) B)
      (_ : Cut (projectum β) C) (x : R s B) (y : R s C) : B = C := by
    obtain ⟨A, a, b⟩ := x
    obtain ⟨L, e, f⟩ := y
    obtain rfl := (u.total _ cs).unique a e
    exact b.unique f
  obtain ⟨δ, d, v⟩ := regular_partial_bound h hd l nr one
  refine ⟨point h (d.trans_le (projectum_le h)), (cut_point h _).2 d, ?_⟩
  rintro ⟨x, k, m, f, bad⟩
  obtain ⟨s, A, a, r⟩ := (u.cover (pair k x)).1 ⟨k, x, rfl, f⟩
  have z (k x) (r : RowAt A k x) : N k x := by
    obtain ⟨j, y, eq, q⟩ := (u.cover (pair k x)).2 ⟨s, A, a, r⟩
    obtain ⟨rfl, rfl⟩ := pair_eq.1 eq
    exact q
  obtain ⟨B, b⟩ := firstBound_of_exists (bound_of_stage h l hd n z no)
  have c := v s B (u.domain _ _ a) b.1.1 ⟨A, a, b⟩
  exact bad (Tame.earlier (b.1.2 _ (n.list.domain _ _ f) ⟨x, m, r⟩) c)

end Matched

include h l in
theorem modify_regular_projectum (hd : projectumCof β = projectum β) (a : Native1 Mem X)
    (n : Native1 Mem D) (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D)
    (q : ¬ Strong Mem X D) :
    ∃ P R, positive X P ∧ Partition (fun x => Mem x P) R ∧
      (∀ i, Native1 Mem (fun x => ¬ R i x) ∧ SameDegree (R i) D) ∧
      ∀ Y, Partition X Y →
        ∀ i, SameDegree (fun x => (Y i x ∧ ¬ Mem x P) ∨ R i x) (join h D (Y i)) := by
  obtain ⟨N, t⟩ := presentation h l.le
  have pp := Matched.proper h l
  have z : ∃ P, positive X P ∧ ∃ G, InjectionTable (point h pp) P G := by
    by_contra no
    apply q
    apply (strong_iff_strict_positive h n m wk a).2
    apply (Matched.strict_boundedCodes h l t a).congr
    intro w
    exact and_iff_right_of_imp fun p =>
      Matched.bounded_of_no_injection h l hd t (fun b => no ⟨_, p, b⟩)
  obtain ⟨P, p, _, k⟩ := z
  obtain ⟨_, g⟩ := grid_injection h (projectum_mCardinal h pp) le_rfl l.le
  obtain ⟨_, r⟩ := g.compose k
  obtain ⟨R, u⟩ := modify_on_grid h (l.trans pp) pp n m wk r p
  exact ⟨_, _, p, u⟩

end OrdinalRecursion.Splitting
