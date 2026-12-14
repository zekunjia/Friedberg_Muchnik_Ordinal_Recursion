module

public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.Exhaustion

@[expose] public section

namespace OrdinalRecursion

open Order Ordinal

universe u
variable {β : Ordinal.{u}} {E V : Obj β → Obj β → Prop}
  {p : Obj β → Obj β → Obj β → Prop}

def SignedProp (positive : Bool) (p : Prop) : Prop := if positive then p else ¬ p

structure Approximates (E : Obj β → Obj β → Prop) (F : Obj β → Obj β → Obj β → Prop) :
    Prop where
  native : Native3 Mem F
  domain : ∀ a i A, F a i A → Cut (sigmaOneCof β) i
  total : ∀ a, TotalOn (sigmaOneCof β) (F a)
  increasing : ∀ a i j A B, F a i A → F a j B → Mem i j → A.val ⊆ B.val
  exact_union : ∀ a x, E a x ↔ ∃ i A, F a i A ∧ Mem x A

namespace Stages

def Content (p : Obj β → Obj β → Obj β → Prop) (a B A : Obj β) : Prop :=
  (∀ x, Mem x A → Mem x B ∧ ∃ y, Mem y B ∧ p a x y) ∧
  (∀ x, Mem x B → ∀ y, Mem y B → ¬ p a x y ∨ Mem x A)

theorem content_iff {a B A : Obj β} :
    Content p a B A ↔ ∀ x, Mem x A ↔ Mem x B ∧ ∃ y, Mem y B ∧ p a x y := by
  constructor
  · intro g x
    refine ⟨g.1 x, ?_⟩
    rintro ⟨hx, y, hy, ok⟩
    exact (g.2 x hx y hy).resolve_left (not_not.mpr ok)
  · intro g
    refine ⟨fun x => (g x).1, fun x hx y hy => ?_⟩
    by_cases yes : p a x y
    · exact .inr ((g x).2 ⟨hx, y, hy, yes⟩)
    · exact .inl yes

theorem content_bounded (b : Matrix3 p) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
    {a A B : Γ → Obj β} (t : Term v a) (r : Term v B) (s : Term v A) :
    Bounded Mem v (fun w => Content p (a w) (B w) (A w)) := by
  have x := Term.last (v := v)
  have q := b.apply t.lift.lift x.lift .last
  exact .conj (.ball s (.conj (.mem .last r.lift) (r.lift.simple.bex q)))
    (.ball r (.ball r.lift (q.neg.disj (.mem x.lift s.lift.lift))))

theorem content_exists (b : Matrix3 p) (a B : Obj β) : ∃! A, Content p a B A := by
  have x := @Term.coord (Obj β) 1 0
  have q := (Term.param B).simple.bex (b.apply (.param a) x.lift .last)
  obtain ⟨A, h⟩ := Bounded.separate (p := fun x => ∃ y, Mem y B ∧ p a x y) q B
  exact ⟨A, content_iff.2 h, fun _ g => obj_ext fun x =>
    ((content_iff.1 g) x).trans (h x).symm⟩

def AtIndex (V : Obj β → Obj β → Prop) (p : Obj β → Obj β → Obj β → Prop)
    (a i A : Obj β) : Prop :=
  ∃ B, V i B ∧ Content p a B A

theorem approximates {h : IsSuccLimit β} (v : Exhaustion h V)
    (b : Matrix3 p) (spec : ∀ a x, E a x ↔ ∃ y, p a x y) :
    Approximates E (AtIndex V p) := by
  constructor
  · have t := @Term.coord (Obj β) 3
    exact ((v.native.apply (t 1).lift .last).conj
      (.matrix (content_bounded b (t 0).lift .last (t 2).lift))).ex
  · rintro a i A ⟨B, e, _⟩
    exact v.domain _ _ e
  · intro a i hi
    obtain ⟨B, e, u⟩ := v.total _ hi
    obtain ⟨A, c, k⟩ := content_exists b a B
    refine ⟨A, ⟨B, e, c⟩, ?_⟩
    rintro F ⟨D, g, d⟩
    have eq := u D g
    subst D
    exact k F d
  · rintro a i j A F ⟨B, e, c⟩ ⟨D, g, d⟩ m z hz
    have u := v.increasing _ _ _ _ e g m
    let x := objOfMem (y := A) hz
    obtain ⟨hx, y, hy, ok⟩ := (content_iff.1 c x).1 hz
    exact (content_iff.1 d x).2 ⟨u hx, y, u hy, ok⟩
  · intro a x
    rw [spec]
    constructor
    · rintro ⟨y, ok⟩
      let z : Obj β := ⟨{x.val, y.val}, (S_rudClosed _).upair x.property y.property⟩
      obtain ⟨i, B, g, hz⟩ := v.covers z
      have m := v.transitive i B g
      have hx : Mem x B := m.mem_trans (y := z.val) (ZFSet.mem_pair.2 (.inl rfl)) hz
      have hy : Mem y B := m.mem_trans (y := z.val) (ZFSet.mem_pair.2 (.inr rfl)) hz
      obtain ⟨A, e, _⟩ := content_exists b a B
      exact ⟨i, A, ⟨B, g, e⟩, (content_iff.1 e x).2 ⟨hx, y, hy, ok⟩⟩
    · rintro ⟨i, A, ⟨B, _, k⟩, hx⟩
      obtain ⟨_, y, _, ok⟩ := (content_iff.1 k x).1 hx
      exact ⟨y, ok⟩

end Stages

theorem native_stages (h : IsSuccLimit β) (n : Native2 Mem E) : ∃ F, Approximates E F := by
  obtain ⟨V, v⟩ := native_exhaustion h
  obtain ⟨p, b, spec⟩ := n.matrix3 h
  exact ⟨_, Stages.approximates v b spec⟩

theorem Approximates.histories {F : Obj β → Obj β → Obj β → Prop}
    (v : Approximates E F) (h : IsSuccLimit β) (a : Obj β) :
    Native2 Mem (Restricted (sigmaOneCof β) (F a)) ∧
      ∀ d : Obj β, Cut (sigmaOneCof β) d → ∃! G, Restricted (sigmaOneCof β) (F a) d G := by
  have n : Native2 Mem (F a) := v.native.apply (.param a) (.coord 0) (.coord 1)
  refine ⟨restriction_native h (sigmaOneCof_le h) n (v.total a), fun d hd => ?_⟩
  apply restriction_total h n (v.total a)
  exact ⟨hd, fun _ hx => (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans hx hd⟩

end OrdinalRecursion
