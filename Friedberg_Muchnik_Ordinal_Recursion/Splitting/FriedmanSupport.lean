module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanRegular
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.CardinalReflection

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet Pairing

universe u
variable {β δ : Ordinal.{u}} {A B : Obj β → Prop} {P D T : Obj β}

theorem add_le_code (a b : Ordinal.{u}) : a + b ≤ code a b := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    by_cases e : b = 0
    · rw [e, add_zero]
      exact left_le _ _
    apply le_of_forall_lt
    intro c hc
    obtain ⟨d, hd, le⟩ := (Ordinal.lt_add_iff e).mp hc
    exact (le.trans (ih d hd)).trans_lt (code_strictMono_right a hd)

theorem alpha_greatest (d : δ < height) (w : ω ≤ δ) (m : MCardinal height δ) : δ ≤ alpha := by
  by_contra! a
  obtain ⟨j, hj, e⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp d
  obtain ⟨n, rfl⟩ := lt_omega0.mp hj
  apply e.not_ge
  suffices ∀ k : ℕ, alpha * k < δ from (this n).le
  intro k
  induction k with
  | zero => simpa using (omega0_pos.trans_le w)
  | succ k ih =>
    rw [Nat.cast_succ, mul_add, mul_one]
    exact (add_le_code _ _).trans_lt (code_lt_cardinal limit m w ih a)

theorem levels : LimitLevels height.{u} := by
  intro ν n
  obtain ⟨i, hi, lt⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp n
  have b := AlephHeight.Blocks.multiples omega_lt_alpha.le
  refine ⟨_, b.maps _ (isSuccLimit_omega0.succ_lt hi), ?_, ?_⟩
  · rw [mul_succ]
    exact isSuccLimit_add _ alpha_limit
  · exact lt.trans ((mul_lt_mul_iff_right₀ alpha_limit.pos).mpr (lt_succ _))

theorem injection (P : Obj height.{u}) : ∃ T, InjectionTable P (point limit proper) T := by
  obtain ⟨μ, m, w, G, g⟩ := levels.inject limit P
  obtain ⟨F, j⟩ := (small_below limit le_rfl proper omega_lt_alpha.le (fun _ => alpha_greatest)
    _ m.1).table limit m.1 proper
  exact g.compose j

def Image (A : Obj β → Prop) (D P T y : Obj β) : Prop :=
  Mem y D ∧ ∃ x, Mem x P ∧ RowAt T x y ∧ A x

theorem image_native (n : Native1 Mem A) (D P T : Obj β) : Native1 Mem (Image A D P T) := by
  have y := @Term.coord (Obj β) 1 0
  have x := Term.last (v := coords (α := Obj β) 1)
  exact (SigmaOne.matrix (.mem y (.param D))).conj
    (((SigmaOne.matrix (.mem x (.param P))).conj
      ((SigmaOne.matrix (.rowAt (.param T) x y.lift)).conj (n.apply x))).ex)

theorem trace_of_image (t : InjectionTable P D T) (g : Internal (Image A D P T)) :
    Internal (fun x => Mem x P ∧ A x) := by
  obtain ⟨I, i⟩ := g
  have b : Bounded Mem (coords 1) (fun w => ∃ y, Mem y I ∧ RowAt T (w 0) y) :=
    (Term.param I).simple.bex (.rowAt (.param T) (Term.coord 0).lift .last)
  obtain ⟨J, j⟩ := Bounded.separate (p := fun x => ∃ y, Mem y I ∧ RowAt T x y) b P
  refine ⟨J, fun x => ?_⟩
  rw [j]
  apply and_congr_right
  intro m
  constructor
  · intro a
    obtain ⟨y, my, h⟩ := t.1 x m
    exact ⟨y, (i y).mp ⟨my, x, m, h, a⟩, h⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨my, z, mz, g, a⟩ := (i y).mpr hy
    exact ((t.2 z mz x m y my y my g h).mpr rfl) ▸ a

def Preimages (T D Y x : Obj β) : Prop :=
  ∃ y, Mem y Y ∧ Mem y D ∧ RowAt T x y

theorem bounded_preimages {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
    {y x : Γ → Obj β} (hy : Term v y) (hx : Term v x) :
    Bounded Mem v (fun w => Preimages T D (y w) (x w)) :=
  hy.simple.bex ((Bounded.mem .last (.param D)).conj (.rowAt (.param T) hx.lift .last))

theorem preimages (P T D Y : Obj β) :
    ∃ U, ∀ x, Mem x U ↔ Mem x P ∧ Preimages T D Y x :=
  Bounded.separate (p := Preimages T D Y) (bounded_preimages (.param Y) (.coord 0)) P

theorem image_strong (t : InjectionTable P D T) : Strong Mem (Image A D P T) A := by
  let R := fun Y N U V => (∀ y, Mem y Y → Mem y D ∧
    ∃ x, Mem x U ∧ Mem x P ∧ RowAt T x y) ∧
    ∀ x, Mem x P → Preimages T D N x → Mem x V
  refine ⟨R, ?_, fun Y N => ?_⟩
  · have c := @Term.coord (Obj β) 4
    have y := Term.last (v := coords (α := Obj β) 4)
    have pos := Bounded.ball (c 0) ((Bounded.mem (R := Mem) .last (.param D)).conj
      ((c 2).lift.simple.bex ((Bounded.mem .last (.param P)).conj (.rowAt (.param T) .last y.lift))))
    have neg := Bounded.ball (.param P)
      ((bounded_preimages (T := T) (D := D) (c 1).lift y).implies (.mem .last (c 3).lift))
    exact .matrix (pos.conj neg)
  · constructor
    · rintro ⟨pos, neg⟩
      obtain ⟨U, u⟩ := preimages P T D Y
      obtain ⟨V, v⟩ := preimages P T D N
      refine ⟨U, V, ⟨?_, fun x mx q => (v x).mpr ⟨mx, q⟩⟩, ?_, ?_⟩
      · intro y my
        obtain ⟨a, x, m, e, _⟩ := pos y my
        exact ⟨a, x, (u x).mpr ⟨m, y, my, a, e⟩, m, e⟩
      · intro x m
        obtain ⟨p, y, my, d, e⟩ := (u x).mp m
        obtain ⟨_, z, mz, g, a⟩ := pos y my
        exact ((t.2 z mz x p y d y d g e).mpr rfl) ▸ a
      · intro x m a
        obtain ⟨p, y, my, d, e⟩ := (v x).mp m
        exact neg y my ⟨d, x, p, e, a⟩
    · rintro ⟨U, V, ⟨p, q⟩, pos, neg⟩
      constructor
      · intro y my
        obtain ⟨d, x, m, g, r⟩ := p y my
        exact ⟨d, x, g, r, pos x m⟩
      · rintro y my ⟨d, x, m, e, a⟩
        exact neg x (q x m ⟨y, my, d, e⟩) a

/-- Every nonzero enumerable degree at the Friedman ordinal bounds an
enumerable subset of the projectum which does not belong to the level. -/
theorem nonzero_image {X : Obj height.{u} → Prop} (n : Native1 Mem X)
    (p : ¬ Strong Mem X (fun _ => False)) :
    ∃ Y, Native1 Mem Y ∧ (∀ y, Y y → Cut alpha y) ∧ ¬ Internal Y ∧ Strong Mem Y X := by
  obtain ⟨P, g⟩ := nonzero_trace n p
  obtain ⟨U, u⟩ := injection P
  exact ⟨_, image_native n (point limit proper) P U, fun _ y => y.1, fun v => g (trace_of_image u v),
    image_strong u⟩

end
end OrdinalRecursion.Splitting.Friedman
