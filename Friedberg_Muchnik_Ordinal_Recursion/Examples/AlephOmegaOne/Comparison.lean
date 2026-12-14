module

public import Friedberg_Muchnik_Ordinal_Recursion.Comparison.Decoder
public import Friedberg_Muchnik_Ordinal_Recursion.Comparison.Weak
public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephHeight.Projectum
public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmegaOne.Marks

namespace OrdinalRecursion.AlephOmegaOne

@[expose] public section
open Ordinal Order Cardinal ZFSet Comparison

universe u

theorem projectum_eq : projectum height.{u} = top :=
  AlephHeight.projectum_eq (aleph0_le_aleph ω₁)

theorem sigmaOneCof_eq : sigmaOneCof height.{u} = ω :=
  AlephHeight.sigmaOneCof_eq (aleph0_le_aleph ω₁)

variable {A B : Obj height.{u} → Prop} {F E L : Obj height.{u} → Obj height.{u} → Prop}
  {b : Ordinal.{u}} {M : Obj height.{u}}

theorem correct (s : Stages E L) (f : Selection F) (a : Marks L F A B b M)
    (n D m W Y G H : Obj height.{u}) (g : L n G) (k : L m H)
    (r : Decode F M n D m W Y) (w : Trace B H D W) : Trace A G D Y := by
  obtain ⟨j, i, T, t, mk, ⟨γ, hg, ej, ed⟩, y, u⟩ := r
  obtain ⟨c, d, _, _, D', G', H', X, W', T', ⟨γ', _, ej', ed'⟩, g', k', t', x, w', p, q, hi, z⟩ :=
    (a n m j i).mp mk
  obtain rfl := toZFSet_injective (ej.trans ej'.symm)
  obtain rfl := (show D = D' from Subtype.ext (ed.symm.trans ed'))
  obtain rfl := (s.total n c).unique g g'
  obtain rfl := (s.total m d).unique k k'
  obtain rfl := trace_unique w w'
  have dEq : D = segment hg := Subtype.ext ed.symm
  obtain rfl := dEq
  obtain rfl := (f.chosen hg).unique t t'
  rwa [(f.valid _ _ t).1 W q i hi Y y X p u z]

theorem reduce (v : Constructible.{u}) (e : ListsLevel (projectum height.{u}) E)
    (s : Stages E L) (f : Selection F) (good : Good (Wins L F A B)) : Weak Mem A B := by
  obtain ⟨b, hb, z⟩ := good
  obtain ⟨M, a⟩ := recorded (L := L) (F := F) (A := A) (B := B) v hb
  apply weak_of_cofinal s.native (native_decode v f M) e s.exact_union (correct s f a)
  intro n G k g hk
  rw [projectum_eq] at hk
  obtain ⟨l, hl, eq⟩ := mem_toZFSet_iff.mp hk
  obtain ⟨r, hr, en⟩ := mem_toZFSet_iff.mp (s.domain _ _ g)
  obtain ⟨m, hm, γ, hg, lγ, i, hi, N, U, J, I, q₁, q₂, q₃, q₄, o⟩ := z r hr l hl
  have nEq : N = n := Subtype.ext (q₁.trans en)
  subst N
  have mk := (a n U J I).mpr ⟨s.domain _ _ g,
    mem_toZFSet_iff.mpr ⟨m, hm, q₂.symm⟩, mem_toZFSet_iff.mpr ⟨γ, hg, q₃.symm⟩,
    mem_toZFSet_iff.mpr ⟨i, hi, q₄.symm⟩, o⟩
  obtain ⟨D, _, H, X, Y, T, d, _, h, t, _, y, x, _, _, u⟩ := o
  refine ⟨D, U, Y, X, H, ?_, h, y, J, I, T, t, mk, d, x, u⟩
  obtain ⟨γ', _, ej, ed⟩ := d
  obtain rfl := toZFSet_injective (q₃.symm.trans ej.symm)
  rwa [Mem, ← eq, ← ed, toZFSet_mem_toZFSet_iff]

/-- Assume V = L and let `β = ℵ^L_{ω₁} · ω`. Any two subsets of `S_β` are comparable
under weak β-reducibility. -/
theorem compare (v : Constructible.{u}) (A B : Obj height.{u} → Prop) :
    Weak Mem A B ∨ Weak Mem B A := by
  obtain ⟨E, n, list⟩ := names limit.{u}
  obtain ⟨L, s⟩ := stages limit sigmaOneCof_eq n
  obtain ⟨F, f⟩ := select v
  exact (win_one v s f A B).imp (reduce v list s f) (reduce v list s f)

theorem weak_comparison_and_cofinalities (v : Constructible.{u}) :
    WeakComparable height.{u} ∧ CofBelow height.{u} := by
  have c : WeakComparable height.{u} := fun A B _ _ => compare v A B
  exact ⟨c, c.cof_below limit⟩

end
end OrdinalRecursion.AlephOmegaOne
