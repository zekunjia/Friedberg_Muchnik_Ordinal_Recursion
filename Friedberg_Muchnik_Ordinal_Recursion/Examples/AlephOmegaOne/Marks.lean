module

public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmegaOne.Indices
public import Friedberg_Muchnik_Ordinal_Recursion.Examples.AlephOmegaOne.Success

namespace OrdinalRecursion.AlephOmegaOne

@[expose] public section
open Ordinal Order ZFSet
open Eval (pair pair_eq simple_pair)

universe u

variable {A B : Obj height.{u} → Prop} {F L : Obj height.{u} → Obj height.{u} → Prop}
  {b : Ordinal.{u}}

def Mark (M n m j i : Obj height.{u}) : Prop :=
  Mem (pair n (pair m (pair j i))) M

def Marks (L F : Obj height.{u} → Obj height.{u} → Prop)
    (A B : Obj height.{u} → Prop) (b : Ordinal.{u}) (M : Obj height.{u}) : Prop :=
  ∀ n m j i, Mark M n m j i ↔
    Cut ω n ∧ Cut ω m ∧ Cut ω₁ j ∧ Cut b i ∧ Win L F A B n m j i

theorem recorded (v : Constructible.{u}) (l : b < top) : ∃ M, Marks L F A B b M := by
  let P := fun z : Obj height.{u} => ∃ n m j i, z = Eval.pair n (Eval.pair m (Eval.pair j i)) ∧
    Cut ω n ∧ Cut ω m ∧ Cut ω₁ j ∧ Cut b i ∧ Win L F A B n m j i
  obtain ⟨γ, hg, w⟩ := cut_cofinal (max_lt l omega_one_lt_top)
  have a {μ : Ordinal.{u}} {x : Obj height.{u}} (h : μ ≤ max b ω₁) (c : Cut μ x) :
      x.val ∈ S (cut γ) := by
    obtain ⟨k, hk, e⟩ := mem_toZFSet_iff.mp c
    rw [← e, toZFSet_mem_S (cut_limit γ)]
    exact hk.trans (h.trans_lt w)
  have r := le_max_right b (ω₁ : Ordinal.{u})
  have s := omega0_lt_omega_one.le.trans r
  obtain ⟨M, m⟩ := pack v (cut_limit γ) (cut_lt_top.mpr hg) P (by
    rintro z ⟨n, m, j, i, rfl, t, u, q, p, _⟩
    exact pair_mem_S (a s t) (pair_mem_S (a s u) (pair_mem_S (a r q) (a (le_max_left _ _) p))))
  refine ⟨M, ?_⟩
  intro n k j i
  rw [Mark, m]
  constructor
  · rintro ⟨n', k', j', i', e, p⟩
    simp only [pair_eq] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    exact p
  · exact fun p => ⟨n, k, j, i, rfl, p⟩

def Decode (F : Obj height.{u} → Obj height.{u} → Prop) (M : Obj height.{u}) :
    ObjRel5 height.{u} :=
  fun n D m W Y => ∃ j i T, F D T ∧ Mark M n m j i ∧ Graph ω₁ cut j D ∧
    Mem Y level ∧ Reads T W i Y

theorem native_decode (v : Constructible.{u}) (f : Selection F) (M : Obj height.{u}) :
    Native5 Mem (Decode F M) := by
  let s := coords (α := Obj height.{u}) 5
  have t := @Term.coord (Obj height.{u}) 5
  have j := (Term.last (v := s)).lift.lift
  have i := (Term.last (v := Bind s)).lift
  have n := (t 0).lift.lift.lift
  have m := (t 2).lift.lift.lift
  have d := (t 1).lift.lift.lift
  have k := (simple_pair n.simple (simple_pair m.simple
    (simple_pair j.simple i.simple))).mem (Term.param M).simple
  have u := bounded_cut v j d
  have y := (t 4).lift.lift.lift
  have r := bounded_reads .last (t 3).lift.lift.lift i y
  exact ((f.native.apply d .last).conj (.matrix
    (k.conj (u.conj ((Bounded.mem y (.param level)).conj r))))).ex.ex.ex

end
end OrdinalRecursion.AlephOmegaOne
