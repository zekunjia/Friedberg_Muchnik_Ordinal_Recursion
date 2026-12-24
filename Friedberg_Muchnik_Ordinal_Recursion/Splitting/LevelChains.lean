module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelClosure
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelTests

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {Γ Δ : Type (u+1)} {φ : Γ → Δ} {v : Scope Δ (Obj extra.{u})}
  {x y z : Γ → Obj height.{u}} {D K U X Y V B T : Obj height.{u}}
  {i : Ordinal.{u}}

def Coincide (D X Y : Obj height.{u}) := Agree D (bit true X) (bit true Y)

def Restore (U B Y K T : Obj height.{u}) :=
  ∀ V, Mem V B → Coincide (block K) V Y → Coincide (productObj U T) V Y → Included Y V

def Chain (B : Obj height.{u}) :=
  ∀ W, Mem W B → ∀ V, Mem V B → Included W V ∨ Included V W

def Omit (B Y I t : Obj height.{u}) :=
  ∃ K, Graph omegaOne alephL I K ∧ ∃ V, Mem V B ∧ Coincide (block K) V Y ∧
    ∃ x, RowAt Y x t ∧ ¬ RowAt V x t

theorem Argument.product (a : Argument φ v x) (b : Argument φ v y) :
    Argument φ v (fun w => productObj (x w) (y w)) := by
  obtain ⟨X, d, h⟩ := a
  obtain ⟨Y, e, i⟩ := b
  refine ⟨_, Long.simple_product d e, fun w => ?_⟩
  rw [h, i]
  rfl

theorem Argument.coincide (a : Argument φ v x) (b : Argument φ v y) (c : Argument φ v z) :
    External φ v (fun w => Coincide (x w) (y w) (z w)) := by
  obtain ⟨X, d, h⟩ := a
  obtain ⟨Y, e, i⟩ := b
  obtain ⟨Z, f, j⟩ := c
  have g := d.ball (Pairing.bounded_equiv (Term.last.simple.mem e.lift)
    (Term.last.simple.mem f.lift))
  refine ⟨_, g, fun w => ?_⟩
  change (∀ t, Mem t (X (φ w)) → (Mem t (Y (φ w)) ↔ Mem t (Z (φ w)))) ↔ _
  rw [h, i, j]
  exact ⟨fun u t => u (up above t), fun u _ m => u (objOfMem (y := x w) m) m⟩

theorem omit_expanded (B Y : Obj height.{u}) : Expanded (Omit B Y) := by
  intro Γ Δ φ v i t a b
  have k := Argument.last (φ := φ) (v := v)
  have V := Argument.last (φ := extend φ) (v := Bind v)
  have x := Argument.last (φ := extend (extend φ)) (v := Bind (Bind v))
  have c := (k.lift.product (.const time)).coincide V (.const Y)
  have d := x.pair b.lift.lift.lift
  have e := ((d.mem (.const Y)).conj (d.mem V.lift).neg).ex
  exact ((a.lift.heightGraph k).conj ((V.mem (.const B)).conj (c.conj e)).ex).ex

theorem covers_cell (hi : i < omegaOne) (li : IsSuccLimit i) (a : Mem X (block (segment hi))) :
    ∃ j, ∃ hj : j < i, Mem X (block (segment (hj.trans hi))) := by
  obtain ⟨r, t, rfl, m, n⟩ := productObj_iff.mp a
  obtain ⟨v, hv, rfl⟩ := (cut_iff limit ((alephL_lt.mpr hi).trans proper).le _).mp m
  obtain ⟨j, hj, d⟩ := alephL_cofinal li hv
  exact ⟨j, hj, productObj_iff.mpr ⟨_, _, rfl, (point_mem limit _ _).2 d, n⟩⟩

theorem chain_restore (hi : i < omegaOne) (li : IsSuccLimit i) (c : Chain B)
    (s : Included Y (block (segment hi))) :
    ∃ j, ∃ hj : j < i, ∃ b, Mem b time ∧ Restore (segment hi) B Y (segment (hj.trans hi)) b := by
  by_cases d : ∃ j, ∃ hj : j < i, ∀ V, Mem V B →
      Coincide (block (segment (hj.trans hi))) V Y → Included Y V
  · obtain ⟨j, hj, e⟩ := d
    exact ⟨j, hj, zeroObj limit, (cut_point limit _).2 omegaOne_limit.pos, fun V m a _ => e V m a⟩
  have n : ∀ I, Cut i I → ∃ t, Mem t time ∧ Omit B Y I t := by
    intro I h
    obtain ⟨j, hj, rfl⟩ := (cut_iff limit (hi.trans (one_lt_alpha.trans proper)).le I).mp h
    by_contra a
    refine d ⟨j, hj, fun V m e z y => ?_⟩
    obtain ⟨r, t, rfl, _, b⟩ := productObj_iff.mp (s z y)
    exact Classical.byContradiction fun o =>
      a ⟨t, b, _, idx_graph (hj.trans hi), V, m, e, r, y, o⟩
  obtain ⟨b, t, p⟩ := Expanded.bound (omit_expanded B Y) hi n
  refine ⟨0, li.pos, b, t, fun V m _ e z g => ?_⟩
  obtain ⟨j, hj, a⟩ := covers_cell hi li (s _ g)
  obtain ⟨u, q, K, k, W, w, h, r, y, o⟩ := p (idx (hj.trans hi)) ((cut_point limit _).2 hj)
  obtain rfl := k.right_unique (idx_graph (hj.trans hi))
  have d := (h _ a).2 g
  rcases c W w V m with b|b
  · exact b _ d
  obtain ⟨_, _, eq, r', _⟩ := productObj_iff.mp (s _ y)
  obtain ⟨rfl, rfl⟩ := pair_eq.mp eq
  exact (o (b _ ((e _ (productObj_iff.mpr ⟨_, _, rfl, r', q⟩)).2 y))).elim

end OrdinalRecursion.Splitting.Friedman.Levels
