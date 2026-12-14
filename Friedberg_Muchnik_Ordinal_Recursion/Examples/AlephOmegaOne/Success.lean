module

public import Friedberg_Muchnik_Ordinal_Recursion.Comparison.Stages
public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmegaOne.Choice
public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmegaOne.Pressing

namespace OrdinalRecursion.AlephOmegaOne

@[expose] public section

open Ordinal Order ZFSet Comparison

universe u

variable {A B : Obj height.{u} → Prop} {F E L : Obj height.{u} → Obj height.{u} → Prop}

theorem trace_exists (v : Constructible.{u}) (A : Obj height.{u} → Prop)
    (G : Obj height.{u}) {γ : Ordinal.{u}} (hg : γ < ω₁) :
    ∃ Y, Trace A G (segment hg) Y ∧ Mem Y level ∧ Sub Y (segment hg) := by
  let D := segment hg
  let X := ZFSet.sep (fun z => ∃ k : Obj height, k.val = z ∧ ∃ x, RowAt G k x ∧ A x) D.val
  have sub : X ⊆ D.val := fun _ hz => (mem_sep.mp hz).1
  have t : X ∈ S top :=
    S_mono (cut_lt_top.mpr (omega_one_limit.succ_lt hg)).le (trace_small v (γ := γ) sub)
  let Y : Obj height := ⟨X, S_mono below.le t⟩
  refine ⟨Y, ?_, t, (sub_iff _ _).mpr sub⟩
  intro k
  constructor
  · intro m
    obtain ⟨d, j, e, p⟩ := mem_sep.mp (show k.val ∈ X from m)
    exact ⟨d, (Subtype.ext e : j = k) ▸ p⟩
  · rintro ⟨d, p⟩
    change k.val ∈ X
    unfold X
    exact mem_sep.mpr ⟨d, k, rfl, p⟩

theorem trace_unique {G D X Y : Obj height.{u}} (p : Trace A G D X) (q : Trace A G D Y) :
    X = Y := obj_ext fun k => (p k).trans (q k).symm

def Win (L F : Obj height.{u} → Obj height.{u} → Prop)
    (A B : Obj height.{u} → Prop) (n m j i : Obj height.{u}) : Prop :=
  ∃ D G H X Y T, Graph ω₁ cut j D ∧ L n G ∧ L m H ∧ F D T ∧
    Trace A G D X ∧ Trace B H D Y ∧ Mem X level ∧ Mem Y level ∧
    Mem i D ∧ Reads T Y i X

def Wins (L F : Obj height.{u} → Obj height.{u} → Prop)
    (A B : Obj height.{u} → Prop) : Relation4.{u} :=
  fun n m γ i => ∃ N M J I, N.val = n.toZFSet ∧ M.val = m.toZFSet ∧
    J.val = γ.toZFSet ∧ I.val = i.toZFSet ∧ Win L F A B N M J I

theorem omega_below : (ω : Ordinal.{u}) < top := omega0_lt_omega_one.trans omega_one_lt_top

theorem win_one (v : Constructible.{u}) (s : Stages E L) (f : Selection F)
    (A B : Obj height.{u} → Prop) :
    Good (Wins L F A B) ∨ Good (Wins L F B A) := by
  apply pressing
  intro n hn m hm γ hg
  let N := point limit (hn.trans (omega_below.trans below))
  let M := point limit (hm.trans (omega_below.trans below))
  let J := point limit (hg.trans (omega_one_lt_top.trans below))
  obtain ⟨G, g, _⟩ := s.total N ((cut_point limit _).mpr hn)
  obtain ⟨H, k, _⟩ := s.total M ((cut_point limit _).mpr hm)
  obtain ⟨X, x, a, d⟩ := trace_exists v A G hg
  obtain ⟨Y, y, b, e⟩ := trace_exists v B H hg
  obtain ⟨T, t, _⟩ := f.chosen hg
  obtain ⟨I, hi, z⟩ := (f.valid _ _ t).2 X a Y b d e
  obtain ⟨i, p, q⟩ := mem_toZFSet_iff.mp (show I.val ∈ (cut γ).toZFSet from hi)
  have l : Graph ω₁ cut J (segment hg) := ⟨γ, hg, rfl, rfl⟩
  refine ⟨i, p, ?_⟩
  rcases z with z | z
  · exact .inr ⟨M, N, J, I, rfl, rfl, rfl, q.symm, segment hg,
      H, G, Y, X, T, l, k, g, t, y, x, b, a, hi, z⟩
  · exact .inl ⟨N, M, J, I, rfl, rfl, rfl, q.symm, segment hg,
      G, H, X, Y, T, l, g, k, t, x, y, a, b, hi, z⟩

end
end OrdinalRecursion.AlephOmegaOne
