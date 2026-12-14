module

public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephHeight.Bounds
public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephHeight.Multiples
public import Friedberg_Muchnik_Ordinal_Recursion.Pairing.Cardinals

namespace OrdinalRecursion.AlephHeight

@[expose] public section

open Ordinal Order Cardinal ZFSet Pairing Addition

universe u

variable {a : Cardinal.{u}} {α β i j : Ordinal.{u}}

noncomputable def encode (α x : Ordinal.{u}) := code (x / α) (x % α)

theorem encode_eq (lt : j < α) : encode α (α * i + j) = code i j := by
  rw [encode, mul_add_div _ lt.ne_bot, div_eq_zero_of_lt lt, add_zero,
    mul_add_mod_self, mod_eq_of_lt lt]

theorem encode_injective (α : Ordinal.{u}) : Function.Injective (encode α) := by
  intro x y e
  obtain ⟨m, n⟩ := code_inj.mp e
  exact (div_add_mod x α).symm.trans (by rw [m, n, div_add_mod])

def Encodes (α : Ordinal.{u}) (x y : Obj β) : Prop :=
  ∃ n u r, Graph ω (α * ·) n u ∧ Cut α r ∧ Sum u r x ∧ Reads α y n r

namespace Blocks

theorem positive (w : ω ≤ α) : 0 < α := omega0_pos.trans_le w

theorem proper (w : ω ≤ α) : α < α * ω := by
  simpa using (mul_lt_mul_iff_right₀ (positive w)).mpr one_lt_omega0

theorem limit (w : ω ≤ α) : IsSuccLimit (α * ω) :=
  isSuccLimit_mul_right (positive w) isSuccLimit_omega0

theorem multiples (w : ω ≤ α) :
    NativeMap (α * ω) ω (α * ω) (α * ·) :=
  ⟨omega0_le_of_isSuccLimit (limit w), le_rfl,
    fun _ hi => (mul_lt_mul_iff_right₀ (positive w)).mpr hi,
    Multiples.native (limit w) (A := point (limit w) (proper w)) rfl⟩

theorem sigmaOneCof_eq (w : ω ≤ α) : sigmaOneCof (α * ω) = ω := by
  refine le_antisymm (recCof_min ⟨(multiples w).dom, _, multiples w, ?_⟩)
    (omega0_le_of_isSuccLimit (sigmaOneCof_limit (limit w)))
  intro j hj
  obtain ⟨i, hi, e⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp hj
  exact ⟨i, hi, e.le⟩

theorem pair_lt (w : ω ≤ α) (card : MCardinal (α * ω) α) (hi : i < ω) (hj : j < α) : code i j < α :=
  code_lt_cardinal (limit w) card w
    (hi.trans_le w) hj

theorem encode_lt (w : ω ≤ α) (card : MCardinal (α * ω) α) (hi : i < α * ω) : encode α i < α :=
  pair_lt w card ((lt_mul_iff_div_lt (positive w).ne').mp hi) (mod_lt _ (positive w).ne')

theorem encodes_native (w : ω ≤ α) :
    Native2 (@Mem (α * ω)) (Encodes α) := by
  have t := @Term.coord (Obj (α * ω)) 2
  have n := (Term.last (v := coords (α := Obj (α * ω)) 2)).lift.lift
  have u := (Term.last (v := Bind (coords (α := Obj (α * ω)) 2))).lift
  have g := (multiples w).native.apply n u
  have c := Bounded.cut (limit w) (proper w).le
    (Term.last (v := Bind (Bind (coords (α := Obj (α * ω)) 2))))
  have s := (sum_native (limit w)).apply u .last (t 0).lift.lift.lift
  have r := bounded_reads (limit w) (proper w) (t 1).lift.lift.lift n .last
  exact (g.conj ((SigmaOne.matrix c).conj (s.conj (.matrix r)))).ex.ex.ex

theorem encodes_iff (w : ω ≤ α) (card : MCardinal (α * ω) α) (x y : Obj (α * ω)) :
    Encodes α x y ↔ Graph (α * ω) (encode α) x y := by
  have h := limit w
  constructor
  · rintro ⟨n, u, r, ⟨i, hi, e, f⟩, c, s, k, _, yk, ik, jk⟩
    obtain ⟨j, hj, g⟩ := mem_toZFSet_iff.mp c
    obtain ⟨p, _, q, _, xp, xq, sum⟩ := (sum_iff h).mp s
    obtain rfl : p = α * i := toZFSet_injective (xp.symm.trans f.symm)
    obtain rfl : q = j := toZFSet_injective (xq.symm.trans g.symm)
    have ik' := toZFSet_injective (e.trans ik.symm)
    have jk' := toZFSet_injective (g.trans jk.symm)
    refine ⟨_, Ordinal.lt_mul_iff.mpr ⟨i, hi, _, hj, rfl⟩, sum.symm, ?_⟩
    rw [encode_eq hj, ik', jk', code_unpair]
    exact yk
  · rintro ⟨p, hp, xp, yp⟩
    obtain ⟨i, hi, j, hj, rfl⟩ := Ordinal.lt_mul_iff.mp hp
    rw [encode_eq hj] at yp
    have ci := hi.trans_le (multiples w).dom
    have cj := hj.trans (proper w)
    have cu := (multiples w).maps i hi
    refine ⟨point h ci, point h cu, point h cj, ⟨i, hi, rfl, rfl⟩, (cut_point h _).mpr hj,
      (sum_iff h).mpr ⟨_, cu, j, cj, rfl, rfl, xp.symm⟩, _, pair_lt w card hi hj, yp, ?_⟩
    rw [unpair_code]
    exact ⟨rfl, rfl⟩

theorem injection (w : ω ≤ α) (card : MCardinal (α * ω) α) : InjectionTarget (α * ω) α :=
  ⟨encode α, ⟨le_rfl, (proper w).le, fun _ => encode_lt w card,
    (encodes_native w).congr fun _ => encodes_iff w card _ _⟩, (encode_injective _).injOn⟩

end Blocks

theorem multiples (ha : ℵ₀ ≤ a) :
    NativeMap (a.ord * ω) ω (a.ord * ω) (a.ord * ·) :=
  Blocks.multiples (omega0_le_ord.mpr ha)

theorem sigmaOneCof_eq (ha : ℵ₀ ≤ a) : sigmaOneCof (a.ord * ω) = ω :=
  Blocks.sigmaOneCof_eq (omega0_le_ord.mpr ha)

theorem pair_lt (ha : ℵ₀ ≤ a) (hi : i < ω) (hj : j < a.ord) : code i j < a.ord :=
  Blocks.pair_lt (omega0_le_ord.mpr ha) (ord_mCardinal (limit ha) (proper ha)) hi hj

theorem encode_lt (ha : ℵ₀ ≤ a) (hi : i < a.ord * ω) : encode a.ord i < a.ord :=
  Blocks.encode_lt (omega0_le_ord.mpr ha) (ord_mCardinal (limit ha) (proper ha)) hi

theorem encodes_native (ha : ℵ₀ ≤ a) :
    Native2 (@Mem (a.ord * ω)) (Encodes a.ord) :=
  Blocks.encodes_native (omega0_le_ord.mpr ha)

theorem encodes_iff (ha : ℵ₀ ≤ a) (x y : Obj (a.ord * ω)) :
    Encodes a.ord x y ↔ Graph (a.ord * ω) (encode a.ord) x y :=
  Blocks.encodes_iff (omega0_le_ord.mpr ha) (ord_mCardinal (limit ha) (proper ha)) x y

theorem injection (ha : ℵ₀ ≤ a) : InjectionTarget (a.ord * ω) a.ord :=
  Blocks.injection (omega0_le_ord.mpr ha) (ord_mCardinal (limit ha) (proper ha))

theorem projectum_eq (ha : ℵ₀ ≤ a) : projectum (a.ord * ω) = a.ord :=
  le_antisymm (projectum_min (injection ha)) (ord_le_projectum (limit ha) (proper ha).le)

theorem low_iff (ha : ℵ₀ < a) :
    CofBelow (a.ord * ω) ↔ projectumCof (a.ord * ω) < a.ord := by
  rw [CofBelow, sigmaOneCof_eq ha.le, projectum_eq ha.le, and_iff_right (omega0_lt_ord.mpr ha)]

end
end OrdinalRecursion.AlephHeight
