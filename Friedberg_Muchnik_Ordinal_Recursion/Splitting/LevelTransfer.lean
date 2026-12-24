module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanBound

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
noncomputable def extra : Ordinal.{u} := height + ω

theorem above : height.{u} < extra := lt_add_of_pos_right _ omega0_pos

theorem extra_limit : IsSuccLimit extra.{u} := isSuccLimit_add _ isSuccLimit_omega0

variable {Γ Δ : Type (u+1)} {φ : Γ → Δ} {v : Scope Δ (Obj extra.{u})}
  {p q : Γ → Prop} {x y : Γ → Obj height.{u}}

noncomputable def extend (φ : Γ → Δ) : Γ × Obj height.{u} → Δ × Obj extra.{u} :=
  fun z => (φ z.1, up above z.2)

def Argument (φ : Γ → Δ) (v : Scope Δ (Obj extra.{u})) (x : Γ → Obj height.{u}) :=
  ∃ X, Simple v X ∧ ∀ a, X (φ a) = up above (x a)

def External (φ : Γ → Δ) (v : Scope Δ (Obj extra.{u})) (p : Γ → Prop) :=
  ∃ P, Bounded Mem v P ∧ ∀ a, P (φ a) ↔ p a

theorem Argument.const (X : Obj height.{u}) : Argument φ v (fun _ => X) :=
  ⟨_, (Term.param (up above X)).simple, fun _ => rfl⟩

theorem Argument.lift (a : Argument φ v x) :
    Argument (extend φ) (Bind v) (fun z => x z.1) := by
  obtain ⟨X, d, h⟩ := a
  exact ⟨_, d.lift, fun _ => h _⟩

theorem Argument.last : Argument (extend φ) (Bind v) Prod.snd :=
  ⟨_, Term.last.simple, fun _ => rfl⟩

theorem Argument.mem (a : Argument φ v x) (b : Argument φ v y) :
    External φ v (fun w => Mem (x w) (y w)) := by
  obtain ⟨X, d, h⟩ := a
  obtain ⟨Y, e, i⟩ := b
  refine ⟨_, d.mem e, fun w => ?_⟩
  rw [h, i]
  rfl

theorem Argument.pair (a : Argument φ v x) (b : Argument φ v y) :
    Argument φ v (fun w => Eval.pair (x w) (y w)) := by
  obtain ⟨X, d, h⟩ := a
  obtain ⟨Y, e, i⟩ := b
  refine ⟨_, simple_pair d e, fun w => ?_⟩
  rw [h, i]
  rfl

theorem Argument.graph {R : Obj height.{u} → Obj height → Prop}
    (r : StrictGraph Mem R) (a : Argument φ v x) (b : Argument φ v y) :
    External φ v (fun w => R (x w) (y w)) := by
  obtain ⟨X, d, h⟩ := a
  obtain ⟨Y, e, i⟩ := b
  have t := r.bounded_raised extra_limit limit above (Term.last (v := v)).lift .last
  refine ⟨_, (t.subst_last e.lift).subst_last d, fun w => ?_⟩
  change Raised R (X (φ w)) (Y (φ w)) ↔ _
  rw [h, i, raised_up]

theorem Argument.top {F : Obj height.{u} → Prop}
    (f : Matrix F) (a : Argument φ v x) (b : Argument φ v y) :
    External φ v (fun w => Exact (fun z => ¬ F z) (block (x w)) (y w)) := by
  obtain ⟨X, d, h⟩ := a
  obtain ⟨Y, e, i⟩ := b
  have t := bounded_top extra_limit above f (Term.last (v := v)).lift .last
  refine ⟨_, (t.subst_last e.lift).subst_last d, fun w => ?_⟩
  change AboveTop _ _ _ (X (φ w)) (Y (φ w)) ↔ _
  rw [h, i]
  unfold AboveTop Exact
  simp only [base_all, raised_up]
  rfl

theorem External.conj (a : External φ v p) (b : External φ v q) :
    External φ v (fun w => p w ∧ q w) := by
  obtain ⟨P, d, h⟩ := a
  obtain ⟨Q, e, i⟩ := b
  exact ⟨_, d.conj e, fun w => and_congr (h w) (i w)⟩

theorem External.implies (a : External φ v p) (b : External φ v q) :
    External φ v (fun w => p w → q w) := by
  obtain ⟨P, d, h⟩ := a
  obtain ⟨Q, e, i⟩ := b
  exact ⟨_, d.implies e, fun w => imp_congr (h w) (i w)⟩

theorem External.neg (a : External φ v p) :
    External φ v (fun w => ¬ p w) := by
  obtain ⟨P, d, h⟩ := a
  exact ⟨_, d.neg, fun w => not_congr (h w)⟩

theorem External.all {f : Γ × Obj height.{u} → Prop}
    (a : External (extend φ) (Bind v) f) : External φ v (fun w => ∀ x, f (w,x)) := by
  obtain ⟨P, d, h⟩ := a
  refine ⟨_, Bounded.ball (.param (base extra_limit above)) d, fun w => ?_⟩
  rw [base_all]
  exact forall_congr' fun z => h (w,z)

theorem External.ex {f : Γ × Obj height.{u} → Prop}
    (a : External (extend φ) (Bind v) f) : External φ v (fun w => ∃ x, f (w,x)) := by
  obtain ⟨P, d, h⟩ := a
  refine ⟨_, (Term.param (base extra_limit above)).simple.bex d, fun w => ?_⟩
  rw [base_exists]
  exact exists_congr fun z => h (w,z)

def Expanded (R : Obj height.{u} → Obj height → Prop) :=
  ∀ {Γ Δ : Type (u+1)} {φ : Γ → Δ} {v : Scope Δ (Obj extra.{u})} {x y},
    Argument φ v x → Argument φ v y → External φ v (fun w => R (x w) (y w))

theorem Expanded.realize {R : Obj height.{u} → Obj height → Prop} (t : Expanded R) :
    ∃ T : Obj extra.{u} → Obj extra → Prop,
    (∀ {Γ : Type (u+1)} {σ : Scope Γ (Obj extra.{u})} {x y : Γ → Obj extra},
      Term σ x → Term σ y → Bounded Mem σ (fun w => T (x w) (y w))) ∧
    ∀ x y, T (up above x) (up above y) ↔ R x y := by
  let v := coords (α := Obj extra.{u}) 2
  let φ := fun w : Obj height.{u} × Obj height => ![up above w.1, up above w.2]
  have a : Argument φ v Prod.fst := ⟨_, (Term.coord 0).simple, fun _ => rfl⟩
  have b : Argument φ v Prod.snd := ⟨_, (Term.coord 1).simple, fun _ => rfl⟩
  obtain ⟨P, q, e⟩ := t a b
  refine ⟨fun x y => P ![x,y], ?_, fun x y => e (x,y)⟩
  intro Γ σ x y u d
  refine q.subst (f := fun w => ![x w, y w]) ?_
  rintro _ ⟨i, rfl⟩
  exact Fin.cases u (fun j => Fin.cases d (fun k => Fin.elim0 k) j) i

end OrdinalRecursion.Splitting.Friedman.Levels
