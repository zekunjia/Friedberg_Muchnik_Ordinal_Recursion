module

namespace OrdinalRecursion

@[expose] public section

universe u
variable {α : Type u}

/-- The pair `(P, N)` is correct for `X` when every `R`-member of `P` belongs to `X`
and every `R`-member of `N` lies outside `X`. -/
def H (R : α → α → Prop) (X : α → Prop) (P N : α) : Prop :=
  (∀ x, R x P → X x) ∧ (∀ x, R x N → ¬ X x)

def Accepts (R : α → α → Prop) (Y : α → Prop)
    (T : α → α → α → α → Prop) (P N : α) : Prop :=
  ∃ U V, T P N U V ∧ H R Y U V

def Disagreements (R : α → α → Prop) (T : α → α → α → α → α → Prop)
    (empty : α) (qual : α → Prop) (A : Bool → α → Prop) : Prop :=
  ∀ (i : Bool) (e : α), ∃ P, qual P ∧
    ¬ ((∀ x, R x P → A i x) ↔ ∃ U V, T e P empty U V ∧ H R (A (!i)) U V)

theorem H.empty_right {R : α → α → Prop} {z : α} (hz : ∀ x, ¬ R x z)
    (X : α → Prop) (P : α) : H R X P z ↔ ∀ x, R x P → X x :=
  ⟨And.left, fun h => ⟨h, fun x hx => (hz x hx).elim⟩⟩

theorem H.empty_left {R : α → α → Prop} {z : α} (hz : ∀ x, ¬ R x z)
    (X : α → Prop) (N : α) : H R X z N ↔ ∀ x, R x N → ¬ X x :=
  ⟨And.right, fun h => ⟨fun x hx => (hz x hx).elim, h⟩⟩

end

end OrdinalRecursion
