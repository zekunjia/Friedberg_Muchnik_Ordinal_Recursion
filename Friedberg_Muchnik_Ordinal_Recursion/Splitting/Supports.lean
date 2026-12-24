module

public import Friedberg_Muchnik_Ordinal_Recursion.High.Trace
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.Restriction

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

noncomputable def remove (P W : Obj β) : Obj β :=
  ⟨P.val \ W.val, (S_rudClosed β).diff P.property W.property⟩

noncomputable def restrictTo (P W : Obj β) := remove P (remove P W)

theorem mem_remove {P W x : Obj β} : Mem x (remove P W) ↔ Mem x P ∧ ¬ Mem x W :=
  ZFSet.mem_sdiff

theorem mem_restrictTo {P W x : Obj β} : Mem x (restrictTo P W) ↔ Mem x P ∧ Mem x W := by
  rw [restrictTo, mem_remove, mem_remove]
  exact and_congr_right fun hp => by simp [hp]

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {p q r : Γ → Obj β}

theorem simple_remove (hp : Simple v p) (hq : Simple v q) :
    Simple v (fun w => remove (p w) (q w)) := by
  intro Δ s f hf F hF
  apply ((hp.subst hf).ball ((((hq.subst hf).lift.mem_term .last).neg).implies hF)).congr
  intro w
  simp only [mem_remove, and_imp]

theorem simple_restrictTo (hp : Simple v p) (hq : Simple v q) :
    Simple v (fun w => restrictTo (p w) (q w)) :=
  simple_remove hp (simple_remove hp hq)

def Included (P Q : Obj β) := ∀ x, Mem x P → Mem x Q

theorem bounded_included (hp : Simple v p) (hq : Simple v q) :
    Bounded Mem v (fun w => Included (p w) (q w)) :=
  hp.ball (hq.lift.mem_term .last)

/-- The rows of G in D × P form the graph of a surjection from D onto P. -/
def Onto (D P G : Obj β) : Prop :=
  (∀ x, Mem x D → ∃ y, Mem y P ∧ RowAt G x y) ∧
  (∀ x, Mem x D → ∀ y, Mem y P → ∀ z, Mem z P → RowAt G x y → RowAt G x z → y = z) ∧
  (∀ y, Mem y P → ∃ x, Mem x D ∧ RowAt G x y)

def ShortSupport (P : Obj β) : Prop :=
  ∃ D G, Cut (sigmaOneCof β) D ∧ Onto D P G

theorem bounded_onto (hd : Term v p) (hp : Term v q) (hg : Term v r) :
    Bounded Mem v (fun w => Onto (p w) (q w) (r w)) := by
  have x := Term.last (v := v)
  have y := Term.last (v := Bind v)
  have row := Bounded.rowAt hg.lift.lift x.lift y
  have hz := Bounded.rowAt hg.lift.lift.lift x.lift.lift .last
  have hr := Bounded.rowAt hg.lift.lift y x.lift
  exact .conj (.ball hd (hp.lift.simple.bex row)) <|
    .conj (.ball hd (.ball hp.lift (.ball hp.lift.lift
      ((Bounded.rowAt hg.lift.lift.lift x.lift.lift y.lift).implies
        (hz.implies (.eq y.lift .last)))))) (.ball hp (hd.lift.simple.bex hr))

theorem short_native (h : IsSuccLimit β) : Native1 Mem (@ShortSupport β) := by
  have x := @Term.coord (Obj β) 1 0
  have d := (Term.last (v := coords (α := Obj β) 1)).lift
  exact (SigmaOne.matrix ((Bounded.cut h (sigmaOneCof_le h) d).conj
    (bounded_onto d x.lift.lift .last))).ex.ex

theorem short_empty (h : IsSuccLimit β) {P : Obj β} (e : ∀ x, ¬ Mem x P) : ShortSupport P :=
  ⟨zeroObj h, P, (cut_point h h.pos).mpr (sigmaOneCof_limit h).pos,
   fun x m => (mem_not_zero h x m).elim, fun x m => (mem_not_zero h x m).elim,
   fun x m => (e x m).elim⟩

theorem ShortSupport.collect (h : IsSuccLimit β) {P : Obj β} (s : ShortSupport P)
    {F : Obj β → Obj β → Prop} (n : Native2 Mem F) (t : ∀ x, Mem x P → ∃ w, F x w) :
    ∃ B, ∀ x, Mem x P → ∃ w, Mem w B ∧ F x w := by
  obtain ⟨D, G, d, tot, fn, onto⟩ := s
  obtain ⟨δ, lt, rfl⟩ := (cut_iff h (sigmaOneCof_le h) D).mp d
  let R := fun k w => ∃ x, Mem x P ∧ RowAt G k x ∧ F x w
  have nr : Native2 Mem R := by
    have c := @Term.coord (Obj β) 2
    have x := Term.last (v := coords (α := Obj β) 2)
    exact ((SigmaOne.matrix (.mem x (.param P))).conj
      ((SigmaOne.matrix (.rowAt (.param G) (c 0).lift x)).conj (n.apply x (c 1).lift))).ex
  obtain ⟨B, b⟩ := proper_native_collection h lt nr (fun k hk => by
    obtain ⟨x, m, g⟩ := tot k hk
    obtain ⟨w, f⟩ := t x m
    exact ⟨w, x, m, g, f⟩)
  refine ⟨B, fun x m => ?_⟩
  obtain ⟨k, hk, g⟩ := onto x m
  obtain ⟨w, hw, y, my, gy, f⟩ := b k hk
  exact ⟨w, hw, (fn k hk y my x m gy g) ▸ f⟩

def Fits (ρ : Ordinal.{u}) (P : Obj β) :=
  ∃ t G, Cut ρ t ∧ InjectionTable P t G

theorem fits_native {ρ : Ordinal.{u}} (h : IsSuccLimit β) (p : ρ ≤ β) : Native1 Mem (Fits (β := β) ρ) := by
  have d := @Term.coord (Obj β) 1 0
  have t := (Term.last (v := coords (α := Obj β) 1)).lift
  exact (SigmaOne.matrix ((Bounded.cut h p t).conj
    (.injectionTable d.lift.lift t .last))).ex.ex

def Small (W : Obj β) : Prop := Fits (projectum β) W

theorem Small.trace (h : IsSuccLimit β) {W : Obj β} (s : Small W)
    {A : Obj β → Prop} (n : Native1 Mem A) : Internal (fun x => Mem x W ∧ A x) := by
  obtain ⟨D, G, d, tot, inj⟩ := s
  obtain ⟨δ, lt, rfl⟩ := (cut_iff h (projectum_le h) D).mp d
  let F := fun y => ∃ x, Mem x W ∧ RowAt G x y ∧ A x
  have nf : Native1 Mem F := by
    have y := @Term.coord (Obj β) 1 0
    have x := Term.last (v := coords (α := Obj β) 1)
    exact ((SigmaOne.matrix (.mem x (.param W))).conj
      ((SigmaOne.matrix (.rowAt (.param G) x y.lift)).conj (n.apply x))).ex
  obtain ⟨I, eq⟩ := high_ordinal_trace h lt nf
  have b : Bounded Mem (coords 1) (fun w => ∃ y, Mem y I ∧ RowAt G (w 0) y) :=
    (Term.param I).simple.bex (.rowAt (.param G) (Term.coord 0).lift .last)
  obtain ⟨J, j⟩ := Bounded.separate (p := fun x => ∃ y, Mem y I ∧ RowAt G x y) b W
  refine ⟨J, fun x => ?_⟩
  rw [j]
  apply and_congr_right
  intro m
  constructor
  · intro a
    obtain ⟨y, my, g⟩ := tot x m
    exact ⟨y, (eq y).mp ⟨my, x, m, g, a⟩, g⟩
  · rintro ⟨y, hy, g⟩
    obtain ⟨my, z, mz, gz, a⟩ := (eq y).mpr hy
    exact ((inj z mz x m y my y my gz g).mpr rfl) ▸ a

end OrdinalRecursion.Splitting
