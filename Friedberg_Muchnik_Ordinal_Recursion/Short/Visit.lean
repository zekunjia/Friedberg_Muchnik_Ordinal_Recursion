module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Primary

@[expose] public section

namespace OrdinalRecursion.Short
open Order Ordinal Schedule Addresses Single High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

variable {E : Obj β → Obj β → Prop} {h l} (B : Base h l)
  {Γ : Type (u + 1)} {s : Scope Γ (Obj β)} {n H G k r C : Γ → Obj β}

theorem primary_test (p : Presentation E) (hn : Term s n) (hh : Term s H)
    (hg : Term s G) (hk : Term s k) (hr : Term s r) (hc : Term s C) :
    SigmaTwo Mem s (fun z => PrimaryAt B E (n z) (H z) (G z) (k z) (r z) (C z)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  unfold PrimaryAt
  apply strict_ex
  apply strict_ex
  apply strict_ex
  apply strict_ex
  apply strict_ex
  apply strict_ex
  apply strict_ex
  apply strict_ex
  apply strict_ex
  apply strict_ex
  have n₀ := hn.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
  have H₀ := hh.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
  have G₀ := hg.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
  have k₀ := hk.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
  have r₀ := hr.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
  have C₀ := hc.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
  have e₀ := (Term.last (v := s)).lift.lift.lift.lift.lift.lift.lift.lift.lift
  have U₀ := (Term.last (v := (Bind s))).lift.lift.lift.lift.lift.lift.lift.lift
  have V₀ := (Term.last (v := (Bind (Bind s)))).lift.lift.lift.lift.lift.lift.lift
  have w₀ := (Term.last (v := (Bind (Bind (Bind s))))).lift.lift.lift.lift.lift.lift
  have u₀ := (Term.last (v := (Bind (Bind (Bind (Bind s)))))).lift.lift.lift.lift.lift
  have a₀ := (Term.last (v := (Bind (Bind (Bind (Bind (Bind s))))))).lift.lift.lift.lift
  have j₀ := (Term.last (v := (Bind (Bind (Bind (Bind (Bind (Bind s)))))))).lift.lift.lift
  have i₀ := (Term.last (v := (Bind (Bind (Bind (Bind (Bind (Bind (Bind s))))))))).lift.lift
  have b₀ := (Term.last (v := (Bind (Bind (Bind (Bind (Bind (Bind (Bind (Bind s)))))))))).lift
  have v₀ := (Term.last (v := (Bind (Bind (Bind (Bind (Bind (Bind (Bind (Bind (Bind s)))))))))))
  have d := simple_left h l (simple_left h l (simple_left h l n₀.simple))
  have a₁ := B.on_test.apply n₀ e₀
  have a₂ := B.query_test.on_simple n₀.simple U₀.simple V₀.simple w₀.simple
  have a₃ := (p.native.apply u₀ U₀).strict
  have a₄ := SigmaOne.strict (SigmaOne.matrix (a₀.simple.eq d))
  have a₅ := SigmaOne.strict (SigmaOne.matrix (source_test h l a₀.simple j₀))
  have a₆ := SigmaOne.strict (SigmaOne.matrix (opposite_test h j₀ i₀))
  have a₇ := SigmaOne.strict (SigmaOne.matrix (born_test h l n₀ G₀ a₀ b₀))
  have a₈ := SigmaOne.strict (SigmaOne.matrix (atBirth_test (h := h) (l := l) n₀ G₀ r₀ b₀ v₀))
  have a₉ := choice_test B p n₀ H₀ G₀ k₀ r₀ i₀ a₀ b₀ v₀ e₀ U₀ V₀ w₀ u₀ C₀
  exact a₁.conj (a₂.conj (a₃.conj (a₄.conj (a₅.conj (a₆.conj (a₇.conj (a₈.conj a₉)))))))

namespace Base
variable (t : StrictCofinalityIndex β)
noncomputable def pos := B.cat.value (first (query t))
noncomputable def neg := B.cat.value (first (second (query t)))
noncomputable def cert := B.cat.value (second (second (query t)))
noncomputable def src (h : IsSuccLimit β) (t : StrictCofinalityIndex β) := side h (first (who t))
end Base

noncomputable def birthMark (h : IsSuccLimit β) (l : CofBelow β) (n G r b : Obj β) : Obj β := by
  classical
  exact if b = n then r else marker (cell h l G b)

theorem atBirth_iff (n G r b v : Obj β) :
    AtBirth h l n G r b v ↔ v = birthMark h l n G r b := by
  by_cases a : b = n <;> simp [AtBirth, birthMark, a]

section
variable {t : StrictCofinalityIndex β} {D F a m X Y : Obj β}

def ChoiceFor (E : Obj β → Obj β → Prop) (t : StrictCofinalityIndex β) (D F a m u b X : Obj β) :=
  ChoiceAt B E (obj h t) D F a m (boolObj h (!Base.src h t)) (obj h (who t)) b
    (birthMark h l (obj h t) F m b) (B.descriptor (who t)) (B.pos t) (B.neg t) (B.cert t) u X

theorem primary_iff :
    PrimaryAt B E (obj h t) D F a m X ↔ B.Primary t ∧ ∃ u b, E u (B.pos t) ∧
      Born h l (obj h t) F (obj h (who t)) b ∧ ChoiceFor B E t D F a m u b X := by
  constructor
  · rintro ⟨e, U, V, w, u, c, j, i, b, v, on, q, y, rfl, src, opp, d, f, g⟩
    obtain ⟨on2, rfl⟩ := (B.on_iff _ _).1 on
    obtain ⟨rfl, rfl, rfl⟩ := (B.query_iff _ _ _ _).1 q
    rw [who_at] at src d g
    obtain rfl := (source_iff h l _ _).1 src
    obtain rfl := (opposite_iff h _ _).1 opp
    obtain rfl := (atBirth_iff _ _ _ _ _).mp f
    exact ⟨on2, u, b, y, d, g⟩
  · rintro ⟨on, u, b, y, d, g⟩
    refine ⟨_, B.pos t, B.neg t, B.cert t, u, obj h (who t), boolObj h (Base.src h t),
      boolObj h (!Base.src h t), b, birthMark h l (obj h t) F m b, (B.on_iff _ _).2 ⟨on, rfl⟩,
      (B.query_iff _ _ _ _).2 ⟨rfl, rfl, rfl⟩, y, (who_at h l t).symm,
      (source_iff h l _ _).2 rfl, (opposite_iff h _ _).2 rfl, d, (atBirth_iff _ _ _ _ _).mpr rfl, g⟩

theorem primary_exists (p : Presentation E) (on : B.Primary t) (D F a m : Obj β) :
    ∃ X, PrimaryAt B E (obj h t) D F a m X := by
  obtain ⟨u, y, _⟩ := p.inverse (B.pos t)
  obtain ⟨b, d⟩ := born_exists h l t F (obj h (who t))
  suffices ∃ X, ChoiceFor B E t D F a m u b X by
    obtain ⟨X, g⟩ := this
    exact ⟨_, (primary_iff B).2 ⟨on, u, b, y, d, g⟩⟩
  unfold ChoiceFor ChoiceAt
  by_cases z : Ready B E (obj h t) D F (boolObj h (!Base.src h t)) (obj h (who t)) b
      (birthMark h l (obj h t) F m b) (B.descriptor (who t)) (B.pos t) (B.neg t) (B.cert t)
  · simp only [z, true_and, not_true, false_and, or_false]
    exact issue_exists h l _ _ _ _ _ _ _
  · exact ⟨_, .inr ⟨z, rfl⟩⟩

theorem primary_unique (p : Presentation E) (x : PrimaryAt B E (obj h t) D F a m X)
    (y : PrimaryAt B E (obj h t) D F a m Y) : X = Y := by
  obtain ⟨_, u, b, e, f, g⟩ := (primary_iff B).1 x
  obtain ⟨_, v, c, e', f', g'⟩ := (primary_iff B).1 y
  obtain rfl := (p.inverse _).unique e e'
  obtain rfl := Minimum.unique h l f f'
  rcases g with ⟨yes, s⟩ | ⟨no, rfl⟩ <;> rcases g' with ⟨yes', s'⟩ | ⟨no', rfl⟩
  · exact s.unique h l s'
  · exact (no' yes).elim
  · exact (no yes').elim
  · rfl

end

end OrdinalRecursion.Short
