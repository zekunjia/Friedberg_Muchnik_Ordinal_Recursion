module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.List
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Rows

@[expose] public section

namespace OrdinalRecursion.Short

open Order Ordinal ZFSet Schedule Single High Pairing

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)
  {n G i r a u B D j b t : Obj β}

def Included (n G i r a u z : Obj β) : Prop :=
  ∃ j, Mem j u ∧ ∃ b, Mem b (projectumObj h l) ∧ ∃ t, Mem t (timeSet h l) ∧
    z = Eval.pair j (Eval.pair b t) ∧ Entry h l n G i r a j b t

noncomputable def box (u : Obj β) : Obj β :=
  productObj u (productObj (projectumObj h l) (timeSet h l))

def Listed (n G i r a u B : Obj β) : Prop :=
  (∀ z, Mem z B → Included h l n G i r a u z) ∧
  ∀ j, Mem j u → ∀ b, Mem b (projectumObj h l) → ∀ t, Mem t (timeSet h l) →
    Entry h l n G i r a j b t → TripleAt B j b t

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {x g s d y q z : Γ → Obj β}

theorem included_test (hn : Term v x) (hg : Term v g) (hi : Term v s) (hr : Term v d)
    (ha : Term v y) (hu : Term v q) (hz : Term v z) :
    Bounded Mem v (fun w => Included h l (x w) (g w) (s w) (d w) (y w) (q w) (z w)) := by
  have j := Term.last (v := v)
  have b := Term.last (v := Bind v)
  have e := entry_test h l hn.lift.lift.lift hg.lift.lift.lift hi.lift.lift.lift
    hr.lift.lift.lift ha.lift.lift.lift j.lift.lift b.lift .last
  have eq := hz.lift.lift.lift.simple.eq
    (Eval.simple_pair j.lift.lift.simple (Eval.simple_pair b.lift.simple Term.last.simple))
  exact hu.simple.bex ((Term.param (projectumObj h l)).simple.bex
    ((Term.param (timeSet h l)).simple.bex (eq.conj e)))

theorem listed_test (hn : Term v x) (hg : Term v g) (hi : Term v s) (hr : Term v d)
    (ha : Term v y) (hu : Term v q) (hz : Term v z) :
    Bounded Mem v (fun w => Listed h l (x w) (g w) (s w) (d w) (y w) (q w) (z w)) := by
  have j := Term.last (v := v)
  have b := Term.last (v := Bind v)
  have e := entry_test h l hn.lift.lift.lift hg.lift.lift.lift hi.lift.lift.lift
    hr.lift.lift.lift ha.lift.lift.lift j.lift.lift b.lift .last
  have v' := bounded_tripleAt hz.lift.lift.lift j.lift.lift b.lift .last
  exact .conj (.ball hz (included_test h l hn.lift hg.lift hi.lift hr.lift ha.lift hu.lift .last))
    (.ball hu (.ball (.param (projectumObj h l)) (.ball (.param (timeSet h l)) (e.implies v'))))

end

theorem listed_exists (n G i r a u : Obj β) : ∃ B, Listed h l n G i r a u B := by
  have test := included_test h l (.param n) (.param G) (.param i) (.param r)
    (.param a) (.param u) (@Term.coord (Obj β) 1 0)
  obtain ⟨T, f⟩ := test.separate (p := Included h l n G i r a u) (box h l u)
  refine ⟨T, fun z v => ((f _).1 v).2, ?_⟩
  intro j hj b hb t ht e
  exact (f _).2 ⟨productObj_iff.2 ⟨_, _, rfl, hj, productObj_iff.2 ⟨_, _, rfl, hb, ht⟩⟩,
    j, hj, b, hb, t, ht, rfl, e⟩

theorem Listed.iff (p : Listed h l n G i r a u B) (z) :
    Mem z B ↔ Included h l n G i r a u z := by
  refine ⟨p.1 _, ?_⟩
  rintro ⟨x, hx, y, hy, v, hv, rfl, e⟩
  exact p.2 x hx y hy v hv e

theorem Listed.unique (p : Listed h l n G i r a u B) (q : Listed h l n G i r a u D) :
    B = D := obj_ext fun z => (p.iff h l z).trans (q.iff h l z).symm

theorem Listed.read (p : Listed h l n G i r a u B) (v : TripleAt B j b t) :
    Mem j u ∧ Cut (projectum β) b ∧ Cut (sigmaOneCof β) t ∧ Entry h l n G i r a j b t := by
  obtain ⟨x, hx, y, hy, s, hs, e, w⟩ := p.1 _ v
  obtain ⟨rfl, eq⟩ := Eval.pair_eq.1 e
  obtain ⟨rfl, rfl⟩ := Eval.pair_eq.1 eq
  exact ⟨hx, hy, hs, w⟩

def Functional (G : Obj β) : Prop := ∀ x m d, RowAt G x m → RowAt G x d → m = d

theorem Wanted.unique {b' t' : Obj β} (f : Functional G)
    (p : Wanted h l n G i r j b t) (q : Wanted h l n G i r j b' t') :
    b = b' ∧ t = t' := by
  obtain ⟨x, _, m, _, mx, v⟩ := p
  obtain ⟨y, _, o, _, oy, w⟩ := q
  rcases v with ⟨z, rfl, rfl⟩ | ⟨z, _, rfl, rfl⟩ <;>
    rcases w with ⟨g, rfl, rfl⟩ | ⟨g, _, rfl, rfl⟩ <;>
    obtain ⟨rfl, u⟩ := z.determines g
  · rw [f x m o mx oy]
    exact ⟨rfl, rfl⟩
  · exact (zero_ne_one h u).elim
  · exact (zero_ne_one h u.symm).elim
  · rw [f x m o mx oy]
    exact ⟨rfl, rfl⟩

theorem Listed.valid (p : Listed h l n G i r a u B) (f : Functional G)
    (hu : Cut (kappa β) u) (ha : Cut (projectum β) a) : ListOK u B := by
  refine ⟨toZFSet_subset_toZFSet_iff.2 (kappa_lt_projectum h l).le hu, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, y, hy, v, hv, rfl, _⟩ := p.1 z hz
    exact ⟨x, hx, y, hy, v, hv, rfl⟩
  · intro j hj
    by_cases w : ∃ x, Mem x (projectumObj h l) ∧ ∃ y, Mem y (timeSet h l) ∧ Wanted h l n G i r j x y
    · obtain ⟨b, hb, t, ht, m⟩ := w
      exact ⟨b, hb, t, ht, p.2 j hj b hb t ht (.inl m)⟩
    · have ht : Cut (sigmaOneCof β) (zeroObj h) := (cut_point h _).2 (sigmaOneCof_limit h).pos
      exact ⟨a, ha, _, ht, p.2 j hj _ ha _ ht (.inr ⟨w, rfl, rfl⟩)⟩
  · intro j _ b hb t ht x hx y hy v w
    rcases (p.read h l v).2.2.2 with z | ⟨no, rfl, rfl⟩ <;>
      rcases (p.read h l w).2.2.2 with z' | ⟨no', rfl, rfl⟩
    · exact z.unique h l f z'
    · exact (no' ⟨_, hb, _, ht, z⟩).elim
    · exact (no ⟨_, hx, _, hy, z'⟩).elim
    · exact ⟨rfl, rfl⟩

end OrdinalRecursion.Short
