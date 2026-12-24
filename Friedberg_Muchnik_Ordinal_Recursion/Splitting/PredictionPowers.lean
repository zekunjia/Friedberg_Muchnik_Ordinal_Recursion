module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PredictionLists

namespace OrdinalRecursion.Splitting.Prediction

@[expose] public section

open Order Ordinal ZFSet High

universe u

variable {β μ σ : Ordinal.{u}} {h : IsSuccLimit β} {a : SuccessorData β σ μ}
  {n k : ℕ}

def StrictFunction (σ : Ordinal.{u}) (P : (Fin n → Obj β) → Obj β → Prop) : Prop :=
  SigmaTwo Mem (coords (n + 1)) (fun w => P (fun i => w i.succ) (w 0)) ∧
  ∀ x, (∀ i, Cut σ (x i)) → ∀ y z, Cut σ y → Cut σ z → P x y → P x z → y = z

private noncomputable def fields : (n : ℕ) → Obj β → Fin n → Obj β
  | 0, _ => Fin.elim0
  | n + 1, w => Fin.cons (fst w) (fields n (snd w))

private theorem simple_fields {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
    (i : Fin n) {x : Γ → Obj β} (u : Simple v x) :
    Simple v (fun w => fields n (x w) i) := by
  induction n generalizing x with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact simple_fst u
    · exact ih j (simple_snd u)

private theorem fields_exist (h : IsSuccLimit β) {y : Ordinal.{u}} (lim : IsSuccLimit y)
    (x : Fin n → Obj β) (hx : ∀ i, Cut y (x i)) :
    ∃ w : Obj β, w.val ∈ S y ∧ fields n w = x := by
  induction n with
  | zero => exact ⟨(ops h).empty, empty_mem_S lim, funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨w, hw, ew⟩ := ih (fun i => x i.succ) (fun i => hx _)
    have m : (x 0).val ∈ S y := by
      obtain ⟨j, hj, e⟩ := mem_toZFSet_iff.mp (hx 0)
      exact e ▸ (toZFSet_mem_S lim).mpr hj
    refine ⟨Eval.pair (x 0) w, pair_mem_S m hw, ?_⟩
    rw [fields, fst_pair, snd_pair, ew]
    exact funext fun i => Fin.cases rfl (fun _ => rfl) i

private def restricted (σ : Ordinal.{u}) (P : (Fin n → Obj β) → Obj β → Prop)
    (x y : Obj β) : Prop :=
  (∀ i, Cut σ (fields n x i)) ∧ Cut σ y ∧ P (fields n x) y

private theorem restricted_strict (h : IsSuccLimit β) (l : σ ≤ β)
    {P : (Fin n → Obj β) → Obj β → Prop} (t : StrictFunction σ P) :
    StrictGraph Mem (restricted σ P) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have c := @Term.coord (Obj β) 2
  have x : ∀ m, Bounded (@Mem β) (coords 2) (fun w => ∀ i, Cut σ (fields m (w 0) i)) := by
    intro m
    have b (j : ℕ) (v : Fin j → Fin m) :
        Bounded (@Mem β) (coords 2) (fun w => ∀ i, Cut σ (fields m (w 0) (v i))) := by
      induction j with
      | zero =>
        exact (Bounded.eq (R := Mem) (c 0) (c 0)).congr (fun _ =>
          ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩)
      | succ j ih =>
        have s := simple_fields (v 0) (c 0).simple
        have d : Bounded (@Mem β) (coords 2)
            (fun w => Cut σ (fields m (w 0) (v 0))) := by
          refine (Bounded.cut h l (@Term.coord (Obj β) 1 0)).subst_simple
            (f := fun w : Fin 2 → Obj β => ![fields m (w 0) (v 0)]) ?_
          rintro _ ⟨i, rfl⟩
          obtain rfl : i = 0 := Subsingleton.elim _ _
          exact s
        exact (d.conj (ih (fun i => v i.succ))).congr fun _ => by rw [Fin.forall_fin_succ]
    exact b m id
  have f : SigmaTwo Mem (coords 2) (fun w => P (fields n (w 0)) (w 1)) := by
    refine SigmaTwo.subst_simple t.1
      (f := fun w : Fin 2 → Obj β => Fin.cons (w 1) (fields n (w 0))) ?_
    rintro _ ⟨i, rfl⟩
    exact Fin.cases (c 1).simple (fun j => simple_fields j (c 0).simple) i
  exact (SigmaOne.matrix (x n)).strict.conj
    ((SigmaOne.matrix (Bounded.cut h l (c 1))).strict.conj f)

theorem closed_powers (s : Outer.System h a) (arity : Fin k → ℕ)
    (P : ∀ i, (Fin (arity i) → Obj β) → Obj β → Prop)
    (p : ∀ i, StrictFunction σ (P i)) :
    ∃ j < σ, ∀ y, s.Good y → j < y → ∀ i x z, (∀ r, Cut y (x r)) → Cut σ z →
      P i x z → Cut y z := by
  have t (i : Fin k) := restricted_strict h a.card.1.le (p i)
  have u (i : Fin k) (x y z : Obj β) (b : restricted σ (P i) x y)
      (c : restricted σ (P i) x z) : y = z := (p i).2 _ b.1 _ _ b.2.1 c.2.1 b.2.2 c.2.2
  obtain ⟨j, hj, tr⟩ := s.closed_under _ t u
  refine ⟨j, hj, ?_⟩
  intro y g jy i x z hx hz e
  obtain ⟨w, hw, eq⟩ := fields_exist h (s.hull_at_good g).limit x hx
  refine tr y g jy i w z hw hz ?_
  unfold restricted
  rw [eq]
  exact ⟨fun r => toZFSet_subset_toZFSet_iff.mpr g.2.1.le (hx r), hz, e⟩

end
end OrdinalRecursion.Splitting.Prediction
