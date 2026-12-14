module

public import Friedberg_Muchnik_Ordinal_Recursion.Definability.Witness
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.Collection
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.Minima

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet

universe u
variable {β δ : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {p : Obj β → Obj β → Obj β → Prop} {E : Obj β → Obj β → Prop}

def Matrix3 (p : Obj β → Obj β → Obj β → Prop) : Prop :=
  Bounded Mem (coords 3) (fun w => p (w 0) (w 1) (w 2))

theorem Matrix3.apply (b : Matrix3 p) {x y z : Γ → Obj β}
    (hx : Term v x) (hy : Term v y) (hz : Term v z) :
    Bounded Mem v (fun w => p (x w) (y w) (z w)) := by
  refine Bounded.subst b (f := fun w => ![x w, y w, z w]) ?_
  rintro _ ⟨i, rfl⟩
  refine Fin.cases hx (fun j => ?_) i
  refine Fin.cases hy (fun k => ?_) j
  exact Fin.cases hz (fun i => Fin.elim0 i) k

theorem Native2.matrix3 (h : IsSuccLimit β) (n : Native2 Mem E) :
    ∃ p, Matrix3 p ∧ ∀ x y, E x y ↔ ∃ z, p x y z := by
  obtain ⟨q, b, e⟩ := SigmaOne.packed h n
  let f := fun w : Fin 3 → Obj β => (![w 0, w 1], w 2)
  refine ⟨fun x y z => q (![x, y], z), b.subst (f := f) ?_, fun x y => e ![x, y]⟩
  intro t ht
  cases ht with
  | last => exact .coord 2
  | prev a =>
    obtain ⟨i, rfl⟩ := a
    refine Fin.cases ?_ (fun j => ?_) i
    · exact .coord 0
    · exact Fin.cases (.coord 1) (fun k => Fin.elim0 k) j

theorem NativeMap.small_range {f : Ordinal.{u} → Ordinal.{u}}
    (a : NativeMap β δ β f) (lt : δ < sigmaOneCof β) :
    ∃ j < β, ∀ i < δ, f i < j := by
  by_contra bad
  apply (not_le_of_gt lt)
  refine recCof_min ⟨a.dom, f, a, ?_⟩
  intro j hj
  by_contra neg
  exact bad ⟨j, hj, fun i hi => lt_of_not_ge fun ge => neg ⟨i, hi, ge⟩⟩

def RowIn (p : Obj β → Obj β → Obj β → Prop) (x B : Obj β) : Prop :=
  ∃ y, Mem y B ∧ ∃ w, Mem w B ∧ p x y w

theorem proper_collection (h : IsSuccLimit β) (dlt : δ < sigmaOneCof β) (b : Matrix3 p)
    (tot : ∀ x, Cut δ x → ∃ y w, p x y w) :
    ∃ B : Obj β, ∀ x, Cut δ x → RowIn p x B := by
  have hd := dlt.le.trans (sigmaOneCof_le h)
  have q : Matrix (RowIn p) := by
    have x := @Term.coord (Obj β) 2 0
    have B := @Term.coord (Obj β) 2 1
    have y := Term.last (v := coords (α := Obj β) 2)
    exact B.simple.bex (B.lift.simple.bex (b.apply x.lift.lift y.lift .last))
  have stage (i) (hi : i < δ) :
      ∃ (j : Ordinal) (bj : j < β), RowIn p (point h (hi.trans_le hd)) (fine h bj) := by
    obtain ⟨y, w, ok⟩ := tot _ ((cut_point h (hi.trans_le hd)).2 hi)
    obtain ⟨r, hr, hy⟩ := mem_fine h y
    obtain ⟨s, hs, hw⟩ := mem_fine h w
    exact ⟨max r s, max_lt hr hs, y, C_mono (le_max_left r s) hy, w,
      C_mono (le_max_right r s) hw, ok⟩
  obtain ⟨f, hf, rows⟩ := CollectionProof.least_stage_map h hd q stage
  obtain ⟨j, bj, bd⟩ := hf.small_range dlt
  refine ⟨fine h bj, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (cut_iff h hd x).1 hx
  obtain ⟨_, y, hy, w, hw, ok⟩ := rows i hi
  exact ⟨y, C_mono (bd i hi).le hy, w, C_mono (bd i hi).le hw, ok⟩

theorem proper_native_collection (h : IsSuccLimit β) (dlt : δ < sigmaOneCof β) (n : Native2 Mem E)
    (tot : ∀ x, Cut δ x → ∃ y, E x y) :
    ∃ B : Obj β, ∀ x, Cut δ x → ∃ y, Mem y B ∧ E x y := by
  obtain ⟨p, b, spec⟩ := n.matrix3 h
  obtain ⟨B, rows⟩ := proper_collection h dlt b (fun x hx => by
    obtain ⟨y, e⟩ := tot x hx
    exact ⟨y, (spec x y).1 e⟩)
  refine ⟨B, fun x hx => ?_⟩
  obtain ⟨y, hy, z, _, ok⟩ := rows x hx
  exact ⟨y, hy, (spec x y).2 ⟨z, ok⟩⟩

def ExactGraph (E : Obj β → Obj β → Prop) (D G : Obj β) : Prop :=
  ∀ z, Mem z G ↔ ∃ x, Mem x D ∧ ∃ y, E x y ∧ z = Eval.pair x y

def FunctionalOn (E : Obj β → Obj β → Prop) (D : Obj β) : Prop :=
  ∀ x, Mem x D → ∃! y, E x y

namespace Restriction

def Bit (p : Obj β → Obj β → Obj β → Prop) (B D z : Obj β) : Prop :=
  ∃ x, Mem x D ∧ ∃ y, Mem y B ∧ ∃ w, Mem w B ∧ p x y w ∧ z = Eval.pair x y

theorem bit_bounded (b : Matrix3 p) {B D z : Γ → Obj β}
    (t : Term v B) (d : Term v D) (r : Term v z) :
    Bounded Mem v (fun w => Bit p (B w) (D w) (z w)) := by
  have x := Term.last (v := v)
  have y := Term.last (v := Bind v)
  have eq := r.lift.lift.lift.simple.eq (Eval.simple_pair x.lift.lift.simple y.lift.simple)
  exact d.simple.bex (t.lift.simple.bex (t.lift.lift.simple.bex
    ((b.apply x.lift.lift y.lift .last).conj eq)))

def Cert (p : Obj β → Obj β → Obj β → Prop) (D G B : Obj β) : Prop :=
  (∀ z, Mem z G → Bit p B D z) ∧
    ∀ x, Mem x D → ∃ y, Mem y B ∧ ∃ w, Mem w B ∧ p x y w ∧ Mem (Eval.pair x y) G

theorem cert_bounded (b : Matrix3 p) {B D G : Γ → Obj β}
    (t : Term v B) (d : Term v D) (r : Term v G) :
    Bounded Mem v (fun u => Cert p (D u) (G u) (B u)) := by
  have x := Term.last (v := v)
  have y := Term.last (v := Bind v)
  have m := (Eval.simple_pair x.lift.lift.simple y.lift.simple).mem r.lift.lift.lift.simple
  exact .conj (.ball r (bit_bounded b t.lift d.lift .last))
    (.ball d (t.lift.simple.bex (t.lift.lift.simple.bex
      ((b.apply x.lift.lift y.lift .last).conj m))))

theorem cert_iff (h : IsSuccLimit β) (dlt : δ < sigmaOneCof β)
    (D : Obj β) (e : D.val = δ.toZFSet) (f : FunctionalOn E D) (b : Matrix3 p)
    (spec : ∀ x y, E x y ↔ ∃ z, p x y z) (G : Obj β) :
    ExactGraph E D G ↔ ∃ B, Cert p D G B := by
  have cut (x : Obj β) : Mem x D ↔ Cut δ x := by unfold Mem Cut; rw [e]
  have rows := proper_collection h dlt b (fun x hx => by
    obtain ⟨y, u, _⟩ := f x ((cut x).2 hx)
    exact ⟨y, (spec x y).1 u⟩)
  constructor
  · intro g
    obtain ⟨B, v⟩ := rows
    refine ⟨B, ?_, ?_⟩
    · intro z hz
      obtain ⟨x, hx, y, hy, eq⟩ := (g z).1 hz
      obtain ⟨a, ha, w, hw, ok⟩ := v _ ((cut x).1 hx)
      have ea := (f x hx).unique hy ((spec x a).2 ⟨w, ok⟩)
      exact ⟨x, hx, a, ha, w, hw, ok, ea ▸ eq⟩
    · intro x hx
      obtain ⟨a, ha, w, hw, ok⟩ := v _ ((cut x).1 hx)
      exact ⟨a, ha, w, hw, ok, (g _).2 ⟨x, hx, a, (spec x a).2 ⟨w, ok⟩, rfl⟩⟩
  · rintro ⟨B, valid, full⟩ z
    constructor
    · intro hz
      obtain ⟨x, hx, y, _, w, _, ok, eq⟩ := valid z hz
      exact ⟨x, hx, y, (spec x y).2 ⟨w, ok⟩, eq⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨a, _, w, _, ok, mem⟩ := full x hx
      have ea := (f x hx).unique ((spec x a).2 ⟨w, ok⟩) hy
      exact ea ▸ mem

end Restriction

end OrdinalRecursion
