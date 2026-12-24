module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanMarks

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {X Y : Obj height.{u} → Prop} {a M : Obj height.{u}}
  {E Q : Obj height.{u} → Obj height → Prop} {F : ObjRel4 height.{u}}

noncomputable def field (T : Obj height.{u}) : Obj height :=
  ⟨⋃₀ (⋃₀ T.val), (S_rudClosed _).sUnion ((S_rudClosed _).sUnion T.property)⟩

theorem low_internal (d : ∀ x, X x → Cut alpha x) (s : ∀ k x y, E k x → E k y → x = y)
    (v : Comparison.Stages E Q) (ca : Cut ω a) (m : Marks (Low X Q a) M) : Internal X := by
  obtain ⟨G, g, u⟩ := v.total _ ca
  let P := fun x => ∃ j, Mem j (field M) ∧ ∃ k, Mem k (field M) ∧
    ∃ D, Mem D (point limit proper) ∧ ∃ y, Mem y (field G) ∧
      RowAt M j k ∧ Graph omegaOne alephL j D ∧ Mem x D ∧ RowAt G k y ∧ Mem x y
  have n : Bounded Mem (coords 1) (fun w => P (w 0)) := by
    let q := coords (α := Obj height.{u}) 1
    have x := (@Term.coord (Obj height.{u}) 1 0).lift.lift.lift.lift
    have j := (Term.last (v := q)).lift.lift.lift
    have k := (Term.last (v := Bind q)).lift.lift
    have D := (Term.last (v := Bind (Bind q))).lift
    have e := (enumeration limit proper).bounded j D
    have r := Bounded.rowAt (.param M) j k
    have c := (Bounded.mem x D).conj ((Bounded.rowAt (.param G) k .last).conj (.mem x .last))
    exact (Term.param (field M)).simple.bex ((Term.param (field M)).simple.bex
      ((Term.param (point limit proper)).simple.bex ((Term.param (field G)).simple.bex
        (r.conj (e.conj c)))))
  obtain ⟨T, t⟩ := Bounded.separate (p := P) n (point limit proper)
  refine ⟨T, fun x => ?_⟩
  rw [t]
  constructor
  · intro hx
    obtain ⟨j, k, D, r, e, mx⟩ := m.cover x (d _ hx)
    obtain ⟨G', y, g', row, agree⟩ := m.read r e
    obtain rfl := u G' g'
    obtain ⟨i, hi, p, eq⟩ := e
    have md : Mem D (point limit proper) := mem_toZFSet_iff.mpr ⟨_, alephL_lt.mpr hi, eq⟩
    exact ⟨d _ hx, j, (RudExpr.pair_components r).1, k, (RudExpr.pair_components r).2,
      D, md, y, (RudExpr.pair_components row).2, r, ⟨i, hi, p, eq⟩, mx, row, (agree x mx).mpr hx⟩
  · rintro ⟨_, j, _, k, _, D, _, y, _, r, e, mx, row, my⟩
    obtain ⟨G', z, g', row', agree⟩ := m.read r e
    obtain rfl := s k y z (v.sub g k y row) (v.sub g' k z row')
    exact (agree x mx).mp my

theorem high_marks (n : Native1 Mem X) (d : ∀ x, X x → Cut alpha x) (z : ¬ Internal X)
    (m : Native1 Mem Y) :
    ∃ F : ObjRel4 height, Native4 Mem F ∧
      (∀ D W k T U, F D W k T → F D W k U → T = U) ∧ ∃ M, Marks (High X Y F) M := by
  obtain ⟨E, e, s, compare⟩ := hull_comparison m
  obtain ⟨Q, q⟩ := Comparison.stages limit sigmaOneCof_eq e
  obtain ⟨F, f, u, read⟩ := decoder.{u}
  refine ⟨F, f, u, (marked_alternative n m q.native f ?_).resolve_left ?_⟩
  · intro i hi
    have b := alephL_lt.mpr hi
    obtain ⟨W, w⟩ := exact_exists n b
    obtain ⟨T, t⟩ := exact_exists m b
    rcases compare _ b (alephL_mem i).1 (alephL_mem i).2 X W T w t with low | high
    · obtain ⟨k, y, ck, r, g⟩ := low
      obtain ⟨a, G, p, row⟩ := (q.exact_union k y).mp r
      exact ⟨a, k, q.domain _ _ p, ck, .inl ⟨G, y, p, row, g⟩⟩
    · obtain ⟨k, ck, g⟩ := read i hi W T (fun x h => ((w x).mp h).1) high
      exact ⟨zeroObj limit, k, (cut_point limit _).mpr omega0_pos, ck, .inr ⟨W, T, w, t, g⟩⟩
  · rintro ⟨a, ca, M, l⟩
    exact z (low_internal d s q ca l)

theorem exact_iff (D W : Obj height.{u}) :
    Exact X D W ↔ Included W D ∧ H Mem X W (remove D W) := by
  constructor
  · exact fun w => ⟨fun x m => ((w x).mp m).1, fun x m => ((w x).mp m).2,
      fun x m y => (mem_remove.mp m).2 ((w x).mpr ⟨(mem_remove.mp m).1, y⟩)⟩
  · rintro ⟨s, p, q⟩ x
    exact ⟨fun m => ⟨s x m, p x m⟩, fun ⟨m, y⟩ =>
      Classical.byContradiction fun no => q x (mem_remove.mpr ⟨m, no⟩) y⟩

theorem negative_test (n : Native1 Mem X) (d : ∀ x, X x → Cut alpha x) (z : ¬ Internal X)
    (m : Native1 Mem Y) : Test Mem (fun x => Cut alpha x ∧ ¬ Y x) X := by
  obtain ⟨F, f, u, M, marks⟩ := high_marks n d z m
  let P := fun x W V => ∃ j k D T, RowAt M j k ∧ Graph omegaOne alephL j D ∧
    Mem x D ∧ Included W D ∧ V = remove D W ∧ F D W k T ∧ ¬ Mem x T
  refine ⟨P, ?_, fun x => ?_⟩
  · let q := coords (α := Obj height.{u}) 3
    have c (i : Fin 3) := (@Term.coord (Obj height.{u}) 3 i).lift.lift.lift.lift
    have j := (Term.last (v := q)).lift.lift.lift
    have k := (Term.last (v := Bind q)).lift.lift
    have D := (Term.last (v := Bind (Bind q))).lift
    have e := (enumeration limit proper).bounded j D
    have r := Bounded.rowAt (.param M) j k
    have eq := (c 2).simple.eq (simple_remove D.simple (c 1).simple)
    have v := (f.apply D (c 1) k .last).conj (.matrix (.neg (.mem (c 0) .last)))
    exact ((SigmaOne.matrix r).conj ((SigmaOne.matrix e).conj
      ((SigmaOne.matrix (.mem (c 0) D)).conj
        ((SigmaOne.matrix (bounded_included (c 1).simple D.simple)).conj
          ((SigmaOne.matrix eq).conj v))))).ex.ex.ex.ex
  · constructor
    · rintro ⟨cx, no⟩
      obtain ⟨j, k, D, r, g, mx⟩ := marks.cover _ cx
      obtain ⟨W, T, w, t, eq⟩ := marks.read r g
      obtain ⟨inc, ok⟩ := (exact_iff D W).mp w
      exact ⟨W, _, ⟨j, k, D, T, r, g, mx, inc, rfl, eq,
        fun my => no ((t x).mp my).2⟩, ok⟩
    · rintro ⟨W, _, ⟨j, k, D, T, r, g, mx, inc, rfl, eq, no⟩, ok⟩
      obtain ⟨W', T', w, t, v⟩ := marks.read r g
      obtain rfl := w.unique ((exact_iff D W).mpr ⟨inc, ok⟩)
      obtain rfl := u _ _ _ _ _ v eq
      obtain ⟨i, hi, _, e⟩ := g
      have cd : Cut alpha D := mem_toZFSet_iff.mpr ⟨_, alephL_lt.mpr hi, e⟩
      exact ⟨cd.of_mem mx, fun y => no ((t x).mpr ⟨mx, y⟩)⟩

theorem noninternal_complete (n : Native1 Mem X) (d : ∀ x, X x → Cut alpha x)
    (z : ¬ Internal X) (m : Native1 Mem Y) : Weak Mem Y X := by
  obtain ⟨E, e⟩ := presentation limit.{u} cof_below.1.le
  let B := fun i => ∃ y, E i y ∧ Y y
  have b : Native1 Mem B :=
    ((e.native.apply (Term.coord 0).lift .last).conj (m.apply .last)).ex
  obtain ⟨P, p, spec⟩ := negative_test n d z b
  let a := zeroObj limit.{u}
  refine ⟨⟨fun x _ _ => Y x, m.apply (.coord 0), fun x => ?_⟩,
    fun x U V => ∃ i, E i x ∧ P i U V, ?_, fun x => ?_⟩
  · exact ⟨fun y => ⟨a, a, y, fun _ g => (mem_not_zero limit _ g).elim,
      fun _ g => (mem_not_zero limit _ g).elim⟩, fun ⟨_, _, y, _⟩ => y⟩
  · have c := @Term.coord (Obj height.{u}) 3
    exact ((e.native.apply .last (c 0).lift).conj (p.apply .last (c 1).lift (c 2).lift)).ex
  · constructor
    · intro no
      obtain ⟨i, g⟩ := e.list.onto x
      have ci := e.list.domain _ _ g
      rw [projectum_eq] at ci
      obtain ⟨U, V, r, ok⟩ := (spec i).mp ⟨ci,
        fun ⟨y, r, a⟩ => no (e.list.single _ _ _ r g ▸ a)⟩
      exact ⟨U, V, ⟨i, g, r⟩, ok⟩
    · rintro ⟨U, V, ⟨i, g, r⟩, ok⟩ y
      exact ((spec i).mpr ⟨U, V, r, ok⟩).2 ⟨x, g, y⟩

end
end OrdinalRecursion.Splitting.Friedman
