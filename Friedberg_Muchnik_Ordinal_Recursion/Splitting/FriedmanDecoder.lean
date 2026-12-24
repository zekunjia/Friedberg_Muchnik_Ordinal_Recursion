module

public import Friedberg_Muchnik_Ordinal_Recursion.Single.Certified
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.CardinalReflection
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanOrdinal
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Supports

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet Pairing

universe u
variable {ι : Ordinal.{u}}

noncomputable def segment (i : ι < omegaOne) : Obj height :=
  point limit ((alephL_lt.mpr i).trans proper)

def Chart (D W P G : Obj height.{u}) : Prop :=
  ∃ i, Stage i P ∧ NoLast i ∧ Mem D i ∧ Mem W P ∧ InjectionTable P D G

theorem chart_native : Native4 Mem (@Chart.{u}) := by
  have c := @Term.coord (Obj height.{u}) 4
  have i := Term.last (v := coords (α := Obj height.{u}) 4)
  have test := (Bounded.noLast i).conj ((Bounded.mem (c 0).lift i).conj
    ((Bounded.mem (c 1).lift (c 2).lift).conj
      (.injectionTable (c 2).lift (c 0).lift (c 3).lift)))
  exact ((SigmaOne.stage i (c 2).lift).conj (.matrix test)).ex

theorem chart_exists (hi : ι < omegaOne) {W : Obj height}
    (sub : Included W (segment hi)) : ∃ P G, Chart (segment hi) W P G := by
  have j := omegaOne_limit.succ_lt hi
  have lt := alephL_mono (lt_succ ι)
  have b := alephL_lt.mpr j
  have m := (alephL_mem (succ ι)).2 _ limit (b.trans proper)
  have l := (alephL_mem ι).2.limit (alephL_mem ι).1
  have p := (alephL_mem (succ ι)).2.reflect l lt W.property (by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_toZFSet_iff.mp
      (show x ∈ (alephL ι).toZFSet from sub (objOfMem (y := W) hx) hx)
    exact (toZFSet_mem_S l).mpr hk)
  obtain ⟨ν, n, u⟩ := mem_fine ((alephL_mem (succ ι)).2.limit (alephL_mem _).1) ⟨W.val, p⟩
  have cl : ClosedPairs (alephL (succ ι)) :=
    fun _ _ => code_lt_cardinal limit m (alephL_mem _).1
  obtain ⟨ρ, r, v, a⟩ := cl.above ((alephL_mem ι).1.trans_lt lt) (max_lt n lt)
  have d := r.trans m.1
  let P : Obj height.{u} := ⟨S ρ, by rw [← C_eq_S v]; exact (C_mem_S limit).mpr d⟩
  obtain ⟨R, e⟩ := ranks_of_level limit v d (P := P) (fun _ x => x)
  have low : ∀ κ < alephL (succ ι), ω ≤ κ → MCardinal height κ → κ ≤ alephL ι := by
    intro κ hk w c
    obtain ⟨k, rfl⟩ := enumOrd_surjective unbounded
      (show κ ∈ cardinals from ⟨w, (lcard_iff limit proper.le (hk.trans b)).mpr c⟩)
    exact alephL_mono.monotone (lt_succ_iff.mp (alephL_mono.lt_iff_lt.mp hk))
  obtain ⟨T, t⟩ := (small_below limit m.1.le lt (alephL_mem ι).1 low _ r).table
    limit d ((alephL_lt.mpr hi).trans proper)
  obtain ⟨G, g⟩ := e.compose t
  refine ⟨P, G, point limit d, (stage_iff limit).mpr ⟨ρ, d, rfl, (C_eq_S v).symm⟩,
    (noLast_point limit d).mpr v, (point_mem limit _ _).mpr (max_lt_iff.mp a).2, ?_, g⟩
  change W.val ∈ S ρ
  rw [← C_eq_S v]
  exact C_mono (max_lt_iff.mp a).1.le u

theorem decoder :
    ∃ F : ObjRel4 height.{u}, Native4 Mem F ∧
      (∀ D W k T U, F D W k T → F D W k U → T = U) ∧
      ∀ ι, ∀ hi : ι < omegaOne, ∀ W T, Included W (segment hi) →
        (∀ ρ < height, IsSuccLimit ρ → alephL ι < ρ → W.val ∈ S ρ → T.val ∈ S ρ) →
        ∃ k, Cut (alephL ι) k ∧ F (segment hi) W k T := by
  let R := fun z y => ∃ D W P G, z = Eval.pair D W ∧ y = Eval.pair P G ∧ Chart D W P G
  have n : Native2 Mem R := by
    let q := coords (α := Obj height.{u}) 2
    have D := (Term.last (v := q)).lift.lift.lift
    have W := (Term.last (v := Bind q)).lift.lift
    have P := (Term.last (v := Bind (Bind q))).lift
    have z := (Term.coord (0 : Fin 2)).lift.lift.lift.lift.simple.eq (D.simple_pair W)
    have y := (Term.coord (1 : Fin 2)).lift.lift.lift.lift.simple.eq (P.simple_pair .last)
    exact ((SigmaOne.matrix z).conj ((SigmaOne.matrix y).conj
      (chart_native.apply D W P .last))).ex.ex.ex.ex
  obtain ⟨E, e, s, a, t⟩ := n.uniformize limit
  let F := fun D W k T => ∃ P G, E (Eval.pair D W) (Eval.pair P G) ∧
    Mem T P ∧ Mem k D ∧ RowAt G T k
  have read {D W P G} (v : E (Eval.pair D W) (Eval.pair P G)) : Chart D W P G := by
    obtain ⟨D', W', P', G', h, l, c⟩ := s _ _ v
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp h
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp l
    exact c
  refine ⟨F, ?_, ?_, ?_⟩
  · have c := @Term.coord (Obj height.{u}) 4
    have p := (Term.last (v := coords (α := Obj height.{u}) 4)).lift
    have eq := e.on_simple ((c 0).lift.lift.simple_pair (c 1).lift.lift) (p.simple_pair .last)
    have x := (c 3).lift.lift
    have k := (c 2).lift.lift
    exact (eq.conj (.matrix ((Bounded.mem x p).conj ((Bounded.mem k (c 0).lift.lift).conj
      (.rowAt .last x k))))).ex.ex
  · rintro D W k T U ⟨P, G, v, m, l, q⟩ ⟨P', G', v', m', _, q'⟩
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp (a _ _ _ v v')
    obtain ⟨_, _, _, _, _, g⟩ := read v
    exact (g.2 T m U m' k l k l q q').mpr rfl
  · intro i hi W T sub large
    obtain ⟨P, G, g⟩ := chart_exists hi sub
    obtain ⟨z, ez⟩ := t (Eval.pair (segment hi) W)
      ⟨Eval.pair P G, _, _, P, G, rfl, rfl, g⟩
    obtain ⟨_, _, Q, J, _, rfl, _⟩ := s _ _ ez
    obtain ⟨j, u, l, m, w, inj⟩ := read ez
    obtain ⟨ρ, r, ej, eq⟩ := (stage_iff limit).mp u
    obtain rfl := show j = point limit r from Subtype.ext ej
    have lr := (noLast_point limit r).mp l
    rw [C_eq_S lr] at eq
    have mt : Mem T Q := by
      rw [Mem, eq]
      rw [Mem, eq] at w
      exact large _ r lr ((point_mem limit _ _).mp m) w
    obtain ⟨k, mk, row⟩ := inj.1 T mt
    exact ⟨k, mk, Q, J, ez, mt, mk, row⟩

end
end OrdinalRecursion.Splitting.Friedman
