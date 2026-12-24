module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Rectangle
public import Friedberg_Muchnik_Ordinal_Recursion.OrderType.Enumeration
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ShortTrace
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TameSelection

@[expose] public section

namespace OrdinalRecursion.Splitting.Matched

open Ordinal Order Eval OrderType
open Tame (Requests Stages)

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)
  {X : Obj β → Prop} {N U : Obj β → Obj β → Prop}
  {s A P Y B x y k : Obj β}

structure Scan (N U : Obj β → Obj β → Prop) : Prop where
  names : Presentation N
  native : Native2 Mem U
  total : TotalOn (sigmaOneCof β) U
  domain : ∀ s A, U s A → Cut (sigmaOneCof β) s
  cover : ∀ z, Requests N z ↔ ∃ s A, U s A ∧ Mem z A

include h l in
theorem scan : ∃ N U : Obj β → Obj β → Prop, Scan N U := by
  obtain ⟨N, n⟩ := presentation h l.1.le
  obtain ⟨U, r⟩ := Tame.stages h n.native.pack_pairs
  exact ⟨_, _, n, r.native, r.total, r.domain, r.cover⟩

theorem Scan.label (d : Scan N U) (a : U s A) (r : RowAt A k x) : N k x := by
  obtain ⟨i, y, e, b⟩ := (d.cover (pair k x)).mpr ⟨s, A, a, r⟩
  obtain ⟨rfl, rfl⟩ := pair_eq.mp e
  exact b

def Slice (P A Y : Obj β) :=
  ∀ k, Mem k Y ↔ Cut (projectum β) k ∧ ∃ x, Mem x P ∧ RowAt A k x

include h l in
theorem slice_exists (P A : Obj β) : ∃ Y, Slice P A Y :=
  Bounded.separate (p := fun k => ∃ x, Mem x P ∧ RowAt A k x)
    ((Term.param P).simple.bex (.rowAt (.param A) (Term.coord 0).lift .last))
    (point h (l.proper h))

theorem Slice.below (e : Slice P A Y) : Below Y :=
  fun _ m => ((e (objOfMem (y := Y) m)).mp m).1

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {p a b : Γ → Obj β}

include h l in
theorem bounded_slice (u : Term v p) (w : Term v a) (t : Term v b) :
    Bounded Mem v (fun r => Slice (p r) (a r) (b r)) := by
  have k := Term.last (v := v)
  have c := (Term.param (v := v) (point h (l.proper h)))
  have e := u.lift.simple.bex (Bounded.rowAt w.lift.lift k.lift .last)
  have m := t.simple.ball ((Bounded.mem k c.lift).conj e)
  have g := c.simple.ball (e.implies (.mem k t.lift))
  exact (m.conj g).congr fun _ => ⟨fun ⟨u, v⟩ x => ⟨u x, fun ⟨m, f⟩ => v x m f⟩,
    fun u => ⟨fun x => (u x).mp, fun x m f => (u x).mpr ⟨m, f⟩⟩⟩

def Reaches (U : Obj β → Obj β → Prop) (P B : Obj β) :=
  ∃ s A Y, U s A ∧ Slice P A Y ∧ LongEnough Y B

def ShortSlices (U : Obj β → Obj β → Prop) (P : Obj β) :=
  ∃ B, Cut (projectum β) B ∧ ¬ Reaches U P B

include h l in
theorem Scan.reaches (d : Scan N U) : Native2 Mem (Reaches U) := by
  let v := coords (α := Obj β) 2
  have t (i : Fin 2) := (@Term.coord (Obj β) 2 i).lift.lift.lift
  have s := (Term.last (v := v)).lift.lift
  have A := (Term.last (v := Bind v)).lift
  have Y := Term.last (v := Bind (Bind v))
  have b := (bounded_slice h l (t 0) A Y).conj (bounded_longEnough h l Y (t 1))
  exact ((d.native.apply s A).conj (.matrix b)).ex.ex.ex

def Pass (X : Obj β → Prop) (P A Y i : Obj β) :=
  (¬ ∃ k, Mem k Y ∧ Index Y k i) ∨
  ∃ k x, Index Y k i ∧ Mem x P ∧ RowAt A k x ∧ X x

def Checked (X : Obj β → Prop) (U : Obj β → Obj β → Prop) (P t : Obj β) :=
  ∃ s i A Y, t = pair s i ∧ U s A ∧ Slice P A Y ∧ Pass X P A Y i

include h l in
theorem Scan.checked_native (d : Scan N U) (a : Native1 Mem X) : Native2 Mem (Checked X U) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let v := coords (α := Obj β) 2
  have t (i : Fin 2) := (@Term.coord (Obj β) 2 i).lift.lift.lift.lift
  have s := (Term.last (v := v)).lift.lift.lift
  have i := (Term.last (v := Bind v)).lift.lift
  have A := (Term.last (v := Bind (Bind v))).lift
  have Y := Term.last (v := Bind (Bind (Bind v)))
  have k := Term.last (v := Bind (Bind (Bind (Bind v))))
  have rank := bounded_index h l Y.lift k i.lift
  have y := (SigmaOne.matrix (.mem .last (t 0).lift.lift)).conj
    ((SigmaOne.matrix (.rowAt A.lift.lift k.lift .last)).conj (a.apply .last))
  have p := (SigmaOne.matrix (Y.simple.bex rank).neg).disj
    (((SigmaOne.matrix (bounded_index h l Y.lift.lift k.lift i.lift.lift)).conj y).ex.ex)
  have e := (t 1).simple.eq (simple_pair s.simple i.simple)
  exact ((SigmaOne.matrix e).conj ((d.native.apply s A).conj
    ((SigmaOne.matrix (bounded_slice h l (t 0) A Y)).conj p))).ex.ex.ex.ex

include h in
theorem Scan.of_stages (n : Presentation N) (u : Stages (Requests N) U) :
    Scan N (Tame.Fresh U) := by
  refine ⟨n, u.fresh_native h, u.fresh_total h, ?_, fun z => ?_⟩
  · rintro s A ⟨B, _, f, _⟩
    exact u.domain _ _ f
  · exact ⟨u.first h, fun ⟨s, A, f, b⟩ => (u.cover z).mpr ⟨s, ((u.fresh_iff f).mp b).1⟩⟩

include h l in
theorem Scan.checked (d : Scan N U) (b : Cut (projectum β) B) (q : ¬ Reaches U P B) :
    positive (Checked X U P) (productObj (point h (l.1.trans_le (projectum_le h))) B) ↔
      positive X P := by
  constructor
  · intro v x m
    obtain ⟨k, u⟩ := d.names.list.onto x
    obtain ⟨s, A, a, z⟩ := (d.cover (pair k x)).mp ⟨k, x, rfl, u⟩
    obtain ⟨Y, y⟩ := slice_exists h l P A
    have mk : Mem k Y := (y k).mpr ⟨d.names.list.domain _ _ u, x, m, z⟩
    obtain ⟨i, e, _⟩ := index_total h l y.below mk
    have mi : Mem i B := by
      obtain ⟨ν, t, rfl⟩ := (cut_iff h (projectum_le h) B).mp b
      have lt := lt_of_not_ge (fun le => q ⟨s, A, Y, a, y, (longEnough_iff h l _).mpr le⟩)
      exact Ordinal.toZFSet_subset_toZFSet_iff.mpr lt.le ((index_range h l).mp ⟨k, e⟩)
    obtain ⟨t, j, C, Z, eq, f, g, r⟩ := v (pair s i) (productObj_iff.mpr
      ⟨s, i, rfl, d.domain _ _ a, mi⟩)
    obtain ⟨rfl, rfl⟩ := pair_eq.mp eq
    obtain rfl := (d.total _ (d.domain _ _ a)).unique a f
    obtain rfl : Y = Z := obj_ext (fun j => (y j).trans (g j).symm)
    obtain ⟨w, x', e', _, row, p⟩ := r.resolve_left (fun no => no ⟨k, mk, e⟩)
    obtain rfl := e.injective h l e'
    exact (d.names.list.single _ _ _ (d.label a row) u) ▸ p
  · intro p t m
    obtain ⟨s, i, rfl, a, _⟩ := productObj_iff.mp m
    obtain ⟨A, f, _⟩ := d.total _ a
    obtain ⟨Y, y⟩ := slice_exists h l P A
    refine ⟨s, i, A, Y, rfl, f, y, or_iff_not_imp_left.mpr fun z => ?_⟩
    obtain ⟨k, mk, e⟩ := not_not.mp z
    obtain ⟨x, mx, r⟩ := ((y _).mp mk).2
    exact ⟨k, x, e, mx, r, p x mx⟩

include h l in
theorem Scan.strict (d : Scan N U) (a : Native1 Mem X) :
    StrictPredicate Mem (fun P => ShortSlices U P ∧ positive X P) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have P := (@Term.coord (Obj β) 1 0).lift
  have B := Term.last (v := coords (α := Obj β) 1)
  have C := (Term.param (v := Bind (coords (α := Obj β) 1))
    (point h (l.1.trans_le (projectum_le h))))
  have u := (SigmaOne.matrix (Bounded.cut h (projectum_le h) B)).strict
  have v := SigmaTwo.rejection ((d.reaches h l).apply P B)
  have e := (Long.simple_product C.lift.simple B.lift.simple).eq Term.last.simple
  have w := (strict_small_rows h l.1 (d.checked_native h l a)).apply P.lift .last
  apply (u.conj (v.conj ((SigmaOne.matrix e).strict.conj w).ex)).ex.congr
  intro t
  constructor
  · rintro ⟨b, c, n, Q, e, _, p⟩
    change productObj (point h (l.1.trans_le (projectum_le h))) b = Q at e
    subst Q
    exact ⟨⟨b, c, n⟩, (d.checked h l c n).mp p⟩
  · rintro ⟨⟨b, c, n⟩, p⟩
    obtain ⟨ν, lt, rfl⟩ := (cut_iff h (projectum_le h) b).mp c
    obtain ⟨I, g⟩ := Long.rectangle_table h l.1 lt
    exact ⟨_, c, n, _, rfl, ⟨_, I, (cut_point h _).mpr (Pairing.code_lt_projectum h l.1 lt), g⟩,
      (d.checked h l c n).mpr p⟩

end OrdinalRecursion.Splitting.Matched
