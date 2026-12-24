module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelTransfer
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanOffers

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {Γ Δ : Type (u+1)} {φ : Γ → Δ} {v : Scope Δ (Obj extra.{u})}
  {p q : Γ → Prop} {x y : Γ → Obj height.{u}} {R : Obj height.{u} → Obj height → Prop}
  {δ : Ordinal.{u}} {D H : Obj height.{u}}

theorem Argument.sub (a : Argument φ v x) (b : Argument φ v y) :
    External φ v (fun w => Included (x w) (y w)) :=
  ((Argument.last.mem a.lift).implies (Argument.last.mem b.lift)).all

theorem Argument.heightGraph (a : Argument φ v x) (b : Argument φ v y) :
    External φ v (fun w => Graph omegaOne alephL (x w) (y w)) :=
  Argument.graph (enumeration limit proper).native.native.strict a b

theorem Expanded.record (t : Expanded R) (d : D.val ∈ S alpha) (h : H.val ∈ S alpha) :
    ∃ T : Obj height.{u}, ∀ x y, RowAt T x y ↔ Mem x D ∧ Mem y H ∧ R x y := by
  obtain ⟨Q, q, e⟩ := t.realize
  have z := (@Term.coord (Obj extra.{u}) 1 0).simple
  have a := ((q (Term.last (v := coords (α := Obj extra.{u}) 1)).lift .last
    ).subst_last (simple_snd z).lift).subst_last (simple_fst z)
  obtain ⟨T, g⟩ := a.separate (p := fun w => Q (fst w) (snd w)) (up above (productObj D H))
  have k := subset_small (D := productObj D H) ((S_rudClosed _).prod d h) T.property
    (fun _ m => ((g (objOfMem (y := T) m)).1 m).1)
  let Y : Obj height.{u} := ⟨T.val, S_mono proper.le k⟩
  refine ⟨Y, fun x y => ?_⟩
  change Mem (pair (up above x) (up above y)) T ↔ _
  rw [g, fst_pair, snd_pair, e]
  change Mem (pair x y) (productObj D H) ∧ _ ↔ _
  have m : Mem (pair x y) (productObj D H) ↔ Mem x D ∧ Mem y H := by
    constructor
    · intro p
      obtain ⟨_, _, eq, a, b⟩ := productObj_iff.mp p
      obtain ⟨rfl, rfl⟩ := pair_eq.mp eq
      exact ⟨a, b⟩
    exact fun v => productObj_iff.mpr ⟨_, _, rfl, v⟩
  rw [m, and_assoc]

theorem time_small : time.{u}.val ∈ S alpha :=
  (toZFSet_mem_S alpha_limit).mpr one_lt_alpha

theorem extra_point {x : Obj extra.{u}} (i : δ ≤ height) (c : Cut δ x) :
    ∃ y, x = up above y ∧ Cut δ y := by
  obtain ⟨a, d, rfl⟩ := (cut_iff extra_limit (i.trans above.le) _).mp c
  exact ⟨point limit (d.trans_le i), rfl, (cut_point limit _).2 d⟩

theorem Expanded.close (n : Expanded R)
    (t : ∀ x, Mem x time → ∃ y, Mem y time ∧ R x y) :
    ∃ γ < omegaOne, IsSuccLimit γ ∧
      ∀ x, Cut γ x → ∃ y, Cut γ y ∧ R x y := by
  obtain ⟨Q, q, e⟩ := n.realize
  let B := fun (_ x y : Obj extra.{u}) => Q x y
  have a : Native3 Mem B := .matrix (q (.coord 1) (.coord 2))
  have b := one_lt_alpha.trans proper
  have u : ∀ x y, Cut ω x → Cut omegaOne y → ∃ z, Cut omegaOne z ∧ B x y z := by
    intro _ y _ d
    obtain ⟨j, rfl, m⟩ := extra_point b.le d
    obtain ⟨z, k, p⟩ := t _ m
    exact ⟨up above z, k, (e _ _).2 p⟩
  obtain ⟨γ, d, g, f⟩ := closed_cut extra_limit (proper.trans above) a u
  refine ⟨γ, d, g, fun x r => ?_⟩
  obtain ⟨z, k, p⟩ := f (zeroObj extra_limit) (up above x)
    ((cut_point extra_limit _).2 omega0_pos) r
  obtain ⟨y, rfl, h⟩ := extra_point (d.trans b).le k
  exact ⟨y, h, (e _ _).1 p⟩

theorem Expanded.bound (n : Expanded R) (d : δ < omegaOne)
    (t : ∀ x, Cut δ x → ∃ y, Mem y time ∧ R x y) :
    ∃ b, Mem b time ∧ ∀ x, Cut δ x → ∃ y, Mem y b ∧ R x y := by
  obtain ⟨Q, q, e⟩ := n.realize
  have w := one_lt_alpha.trans (proper.trans above)
  let S := fun x y => Cut δ x ∧ Cut omegaOne y ∧ Q x y
  have a : Native2 Mem S := .matrix ((Bounded.cut extra_limit (d.trans w).le (.coord 0)).conj
    ((Bounded.cut extra_limit w.le (.coord 1)).conj (q (.coord 0) (.coord 1))))
  obtain ⟨W, m, s, u⟩ := uniformization extra_limit _ a
  have z : TotalOn δ W := by
    intro x k
    obtain ⟨j, rfl, p⟩ := extra_point (d.trans (one_lt_alpha.trans proper)).le k
    obtain ⟨y, h, g⟩ := t _ p
    exact u _ ⟨up above y, k, h, (e _ _).2 g⟩
  obtain ⟨g, maps, eq⟩ := graph_of_total extra_limit (d.trans w).le w.le
    (fun _ _ h => (s _ _ h).1) (fun _ _ h => (s _ _ h).2.1) z
  change W = Graph δ g at eq
  subst W
  obtain ⟨b, hb, l⟩ := omegaOne_regular extra_limit (proper.trans above).le _ d g
    ⟨(d.trans w).le, w.le, maps, m⟩
  refine ⟨idx hb, (cut_point limit _).2 hb, fun x k => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (cut_iff limit (d.trans (one_lt_alpha.trans proper)).le _).mp k
  refine ⟨idx (maps i hi), (point_mem limit _ _).2 (l _ hi), ?_⟩
  exact (e _ _).1 (s _ _ ⟨i, hi, rfl, rfl⟩).2.2

end OrdinalRecursion.Splitting.Friedman.Levels
