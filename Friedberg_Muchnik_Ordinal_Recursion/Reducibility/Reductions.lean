module

public import Friedberg_Muchnik_Ordinal_Recursion.Reducibility.Tables

@[expose] public section

namespace OrdinalRecursion

universe u
variable {α Γ : Type u} {R : α → α → Prop}
  {X Y Z : α → Prop} {v : Scope Γ α} {x y z : Γ → α}

def Single (R : α → α → Prop) (s a : α) : Prop :=
  R a s ∧ ∀ b, R b s → b = a

def Join (R : α → α → Prop) (s a b : α) : Prop :=
  (∀ t, R t a → R t s) ∧ (∀ t, R t b → R t s) ∧
    ∀ t, R t s → R t a ∨ R t b

theorem Bounded.single (hx : Term v x) (hy : Term v y) :
    Bounded R v (fun w => Single R (x w) (y w)) :=
  .conj (.mem hy hx) (.ball hx (.eq .last hy.lift))

theorem Bounded.join (hx : Term v x) (hy : Term v y) (hz : Term v z) :
    Bounded R v (fun w => Join R (x w) (y w) (z w)) :=
  .conj (.ball hy (.mem .last hx.lift)) <|
    .conj (.ball hz (.mem .last hx.lift))
      (.ball hx ((Bounded.mem .last hy.lift).disj (.mem .last hz.lift)))

theorem SupportOps.join (o : SupportOps R) (a b : α) : Join R (o.union a b) a b :=
  ⟨fun _ h => (o.union_spec _ _ _).2 (.inl h),
   fun _ h => (o.union_spec _ _ _).2 (.inr h), fun _ => (o.union_spec _ _ _).1⟩

theorem H.join_iff {U V a b c d : α} (hu : Join R U a c) (hv : Join R V b d) :
    H R X U V ↔ H R X a b ∧ H R X c d := by
  constructor
  · intro h
    exact ⟨⟨fun _ g => h.1 _ (hu.1 _ g), fun _ g => h.2 _ (hv.1 _ g)⟩,
      ⟨fun _ g => h.1 _ (hu.2.1 _ g), fun _ g => h.2 _ (hv.2.1 _ g)⟩⟩
  · rintro ⟨h, k⟩
    exact ⟨fun t g => (hu.2.2 t g).elim (h.1 t) (k.1 t),
      fun t g => (hv.2.2 t g).elim (h.2 t) (k.2 t)⟩

theorem Strong.refl (R : α → α → Prop) (X : α → Prop) : Strong R X X := by
  refine ⟨fun P N U V => U = P ∧ V = N, ?_, ?_⟩
  · exact .matrix (.conj (.eq (.coord 2) (.coord 0)) (.eq (.coord 3) (.coord 1)))
  · intro P N
    constructor
    · exact fun h => ⟨P, N, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩
      exact h

theorem Strong.trans (h : Strong R X Y) (k : Strong R Y Z) : Strong R X Z := by
  obtain ⟨F, hf, hF⟩ := h
  obtain ⟨G, hg, hG⟩ := k
  refine ⟨fun P N U V => ∃ a b, F P N a b ∧ G a b U V, ?_, ?_⟩
  · let v₀ : Scope (Fin 4 → α) α := coords 4
    have t := @Term.coord α 4
    have a := Term.last (v := v₀)
    have b := Term.last (v := Bind v₀)
    exact ((hf.apply (t 0).lift.lift (t 1).lift.lift a.lift b).conj
      (hg.apply a.lift b (t 2).lift.lift (t 3).lift.lift)).ex.ex
  · intro P N
    rw [hF]
    constructor
    · rintro ⟨a, b, f, y⟩
      obtain ⟨U, V, g, z⟩ := (hG a b).1 y
      exact ⟨U, V, ⟨a, b, f, g⟩, z⟩
    · rintro ⟨U, V, ⟨a, b, f, g⟩, z⟩
      exact ⟨a, b, f, (hG a b).2 ⟨U, V, g, z⟩⟩

theorem Strong.separate (o : SupportOps R) (h : Strong R X Y) : Separate R X Y := by
  obtain ⟨T, ht, hT⟩ := h
  constructor
  · exact ⟨fun P => T P o.empty, ht.apply (.coord 0) (.param _) (.coord 1) (.coord 2),
      fun P => (H.empty_right o.empty_spec X P).symm.trans (hT P o.empty)⟩
  · exact ⟨T o.empty, ht.apply (.param _) (.coord 0) (.coord 1) (.coord 2),
      fun N => (H.empty_left o.empty_spec X N).symm.trans (hT o.empty N)⟩

theorem Separate.strong (o : SupportOps R) (h : Separate R X Y) : Strong R X Y := by
  obtain ⟨⟨F, hf, hF⟩, ⟨G, hg, hG⟩⟩ := h
  refine ⟨fun P N U V => ∃ a b c d,
    F P a b ∧ G N c d ∧ Join R U a c ∧ Join R V b d, ?_, ?_⟩
  · let v₀ : Scope (Fin 4 → α) α := coords 4
    have t := @Term.coord α 4
    have a := (Term.last (v := v₀)).lift.lift.lift
    have b := (Term.last (v := Bind v₀)).lift.lift
    have c := (Term.last (v := Bind (Bind v₀))).lift
    have d := Term.last (v := Bind (Bind (Bind v₀)))
    have f := hf.apply (t 0).lift.lift.lift.lift a b
    have g := hg.apply (t 1).lift.lift.lift.lift c d
    exact (f.conj (g.conj (.matrix (.conj (.join (t 2).lift.lift.lift.lift a c)
      (.join (t 3).lift.lift.lift.lift b d))))).ex.ex.ex.ex
  · intro P N
    constructor
    · rintro ⟨p, n⟩
      obtain ⟨a, b, f, y⟩ := (hF P).1 p
      obtain ⟨c, d, g, y'⟩ := (hG N).1 n
      exact ⟨_, _, ⟨a, b, c, d, f, g, o.join a c, o.join b d⟩,
        (H.join_iff (o.join a c) (o.join b d)).2 ⟨y, y'⟩⟩
    · rintro ⟨U, V, ⟨a, b, c, d, f, g, u, v'⟩, y⟩
      obtain ⟨y₀, y₁⟩ := (H.join_iff u v').1 y
      exact ⟨(hF P).2 ⟨a, b, f, y₀⟩, (hG N).2 ⟨c, d, g, y₁⟩⟩

theorem strong_iff_separate (o : SupportOps R) : Strong R X Y ↔ Separate R X Y :=
  ⟨Strong.separate o, Separate.strong o⟩

theorem Test.singleton (o : SupportOps R) (h : Test R (fun P => ∀ x, R x P → X x) Y) :
    Test R X Y := by
  obtain ⟨F, hf, hF⟩ := h
  refine ⟨fun x U V => ∃ s, Single R s x ∧ F s U V, ?_, ?_⟩
  · have t := @Term.coord α 3
    exact ((SigmaOne.matrix (.single .last (t 0).lift)).conj
      (hf.apply .last (t 1).lift (t 2).lift)).ex
  · intro x
    constructor
    · intro hx
      have hs : Single R (o.singleton x) x :=
        ⟨(o.singleton_spec _ _).2 rfl, fun _ => (o.singleton_spec _ _).1⟩
      obtain ⟨U, V, f, y⟩ := (hF (o.singleton x)).1
        (fun t h => (hs.2 t h).symm ▸ hx)
      exact ⟨U, V, ⟨_, hs, f⟩, y⟩
    · rintro ⟨U, V, ⟨s, hs, f⟩, y⟩
      exact (hF s).2 ⟨U, V, f, y⟩ x hs.1

theorem Strong.weak (o : SupportOps R) (h : Strong R X Y) : Weak R X Y := by
  obtain ⟨p, n⟩ := h.separate o
  exact ⟨p.singleton o, n.singleton o⟩

theorem Disagreements.not_strong {T : α → α → α → α → α → Prop}
    {empty : α} {qual : α → Prop} {A : Bool → α → Prop}
    (h : Disagreements R T empty qual A) (he : ∀ x, ¬ R x empty)
    (ht : Enumerates R T) (i : Bool) : ¬ Strong R (A i) (A (!i)) := by
  rintro ⟨E, hE, good⟩
  obtain ⟨e, g⟩ := ht E hE
  obtain ⟨P, _, bad⟩ := h i e
  apply bad
  exact (H.empty_right he _ P).symm.trans <| (good P empty).trans <| by
    unfold Accepts
    simp only [g]

end OrdinalRecursion
