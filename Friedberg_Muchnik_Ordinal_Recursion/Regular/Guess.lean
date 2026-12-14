module

public import Friedberg_Muchnik_Ordinal_Recursion.MatrixTest.NativeReflection
public import Friedberg_Muchnik_Ordinal_Recursion.Outer.Selection
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Closure
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Stable

@[expose] public section

namespace OrdinalRecursion.Regular

open Ordinal Order ZFSet Hull MatrixTest Pairing

universe u
variable {β μ δ θ : Ordinal.{u}} {E : Obj β → Obj β → Prop}

def Functional (E : Obj β → Obj β → Prop) : Prop :=
  ∀ x y z, E x y → E x z → y = z

def Closed (δ : Ordinal.{u}) (E : Obj β → Obj β → Prop) : Prop :=
  ∀ x y, Cut δ x → Cut (projectum β) y → E x y → Cut δ y

structure Predictor (h : IsSuccLimit β) (G : Obj β → Obj β → Prop) : Prop where
  bounded : Matrix G
  small : ∀ δ < projectum β, ∃ τ < projectum β, IsSuccLimit τ ∧
    ∀ D z, D.val = δ.toZFSet → G D z → z.val ∈ S τ
  predicts : ∀ ⦃E : Obj β → Obj β → Prop⦄, Native2 Mem E → Functional E →
    ∀ ⦃P : Obj β → Prop⦄, Native1 Mem P → ∀ θ < projectum β,
      ∃ δ < projectum β, θ < δ ∧ IsSuccLimit δ ∧ ClosedPairs δ ∧ Closed δ E ∧
      ∃ D z, D.val = δ.toZFSet ∧ G D z ∧ ∀ x, Mem x z ↔ Cut δ x ∧ P x

theorem pair_closure (h : IsSuccLimit β) (hc : sigmaOneCof β < projectum β)
    (hd : projectumCof β = projectum β)
    (n : Native2 Mem E) (s : Functional E) (ht : θ < projectum β) :
    ∃ δ < projectum β, θ < δ ∧ IsSuccLimit δ ∧ ClosedPairs δ ∧ Closed δ E := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let R := fun x y => E x y ∨ Decode y x x
  have nr : Native2 Mem R := n.disj ((native_decode h).apply (.coord 1) (.coord 0) (.coord 0))
  have b : LocallyBounded R := by
    intro α ha
    obtain ⟨a, lt, g⟩ := regular_partial_bound h hd ha n (fun _ _ _ _ _ _ => s _ _ _)
    refine ⟨max a (code α α), max_lt lt (code_lt_projectum h ha ha), ?_⟩
    intro x y hx hy r
    rcases r with e | d
    · exact toZFSet_subset_toZFSet_iff.2 (le_max_left _ _) (g x y hx hy e)
    · obtain ⟨i, hi, rfl⟩ := (cut_iff h (ha.le.trans (projectum_le h)) _).1 hx
      obtain ⟨j, hj, rfl⟩ := (cut_iff h (projectum_le h) _).1 hy
      obtain rfl := (decode_point h _ _ _).mp d
      exact (cut_point h _).mpr ((code_lt_rectangle hi hi).trans_le (le_max_right _ _))
  obtain ⟨δ, lt, t, l, closed⟩ := regular_closure h hc hd nr b ht
  refine ⟨δ, lt, t, l, ?_, fun _ _ x y e => closed _ _ x y (.inl e)⟩
  intro i j hi hj
  let k := max i j
  have hk := max_lt hi hj
  have kp := hk.trans lt
  have ck := code_lt_projectum h kp kp
  have le : code i j ≤ code k k := (code_strictMono_left j).monotone (le_max_left _ _) |>.trans
    ((code_strictMono_right k).monotone (le_max_right _ _))
  have x := (cut_point h (kp.trans_le (projectum_le h))).mpr hk
  have y := (cut_point h (ck.trans_le (projectum_le h))).mpr ck
  exact le.trans_lt ((cut_point h _).mp (closed _ _ x y (.inr ((decode_point h _ _ _).mpr rfl))))

theorem cardinal_above (h : IsSuccLimit β) (hc : sigmaOneCof β < projectum β)
    (hd : projectumCof β = projectum β) (no : ¬ ∃ μ, Previous β μ) (ht : θ < projectum β) :
    ∃ μ < projectum β, θ < μ ∧ ω ≤ μ ∧ MCardinal β μ := by
  by_contra bad
  have hb := max_lt ht ((omega0_le_of_isSuccLimit (sigmaOneCof_limit h)).trans_lt hc)
  have hb' := hb.trans_le (projectum_le h)
  let μ := internalCardinality β (max θ ω)
  have hm : μ < projectum β := (internalCardinality_le h hb').trans_lt hb
  have hw : ω ≤ μ := omega_le_internalCardinality h hb' (le_max_right _ _)
  refine no ⟨μ, projectum_mCardinal h (regular_proper h hc hd), hm, hw,
    internalCardinality_mCardinal h hb', ?_⟩
  intro κ hk hω hκ
  apply hκ.le_internalCardinality h _ hb'
  exact (le_of_not_gt fun t => bad ⟨κ, hk, t, hω, hκ⟩).trans (le_max_left _ _)

theorem limit_predictor (h : IsSuccLimit β) (hc : sigmaOneCof β < projectum β)
    (hd : projectumCof β = projectum β) (no : ¬ ∃ μ, Previous β μ) :
    Predictor h (fun D z => ∀ x, Mem x z → Mem x D) := by
  refine ⟨.ball (.coord 1) (.mem .last (Term.coord 0).lift), ?_, ?_⟩
  · intro δ lt
    obtain ⟨μ, hm, dm, om, mc⟩ := cardinal_above h hc hd no lt
    obtain ⟨τ, ht, mt, ot, tc⟩ := cardinal_above h hc hd no hm
    refine ⟨τ, ht, tc.isSuccLimit h ot, fun D z eq sub => ?_⟩
    have l := mc.isSuccLimit h om
    apply reflect_subset_of_le_projectum h (uniformization h) tc ht.le l mt z.property
    intro x hx
    have c : x ∈ D.val := sub (objOfMem (y := z) hx) hx
    rw [eq] at c
    obtain ⟨i, hi, rfl⟩ := mem_toZFSet_iff.mp c
    exact (toZFSet_mem_S l).mpr (hi.trans dm)
  · intro E e s P p θ ht
    obtain ⟨δ, lt, t, l, cl, closed⟩ := pair_closure h hc hd e s ht
    obtain ⟨z, m⟩ := high_ordinal_trace h lt p
    exact ⟨δ, lt, t, l, cl, closed, point h (lt.trans_le (projectum_le h)), z, rfl,
      fun x hx => ((m x).mpr hx).1, fun x => (m x).symm⟩

theorem successor_predictor (h : IsSuccLimit β) (a : Previous β μ) : ∃ G, Predictor h G := by
  let s := a.supply h
  obtain ⟨W, w⟩ := Outer.selection_exists h s
  let L := Outer.Record.carrier h s
  let G := fun D z => ∃ T, Mem T L ∧ ∃ R, Mem R L ∧ ∃ B, Mem B L ∧ W D T R B ∧ Mem z T
  refine ⟨G, ?_, ?_, ?_⟩
  · have t := @Term.coord (Obj β) 2
    have T := Term.last (v := coords (α := Obj β) 2)
    have R := Term.last (v := Bind (coords (α := Obj β) 2))
    have c := w.bounded (t 0).lift.lift.lift T.lift.lift R.lift .last
    exact (Term.param L).simple.bex ((Term.param L).simple.bex ((Term.param L).simple.bex
      (c.conj (.mem (t 1).lift.lift.lift T.lift.lift))))
  · intro δ lt
    obtain ⟨T, R, B, f⟩ := w.total lt
    obtain ⟨τ, ht, l, _, _, eq, _⟩ := w.spec lt f
    refine ⟨τ, ht, l, ?_⟩
    rintro D z de ⟨Y, _, _, _, _, _, g, m⟩
    have d : D = point h (lt.trans s.card.1) := Subtype.ext de
    subst D
    obtain rfl := (w.single f g).1
    rw [← eq]
    exact m
  · intro E e single P p θ ht
    obtain ⟨m, b, ref⟩ := e.reflection h
    have n : Native2 Mem (fun x _ => P x) := p.apply (.coord 0)
    obtain ⟨k, q, c, eq⟩ := represent h n
    have id : P = fun x => Holds q c x x := funext fun x => congrFun (congrFun eq x) x
    let r := Fin.append b c
    obtain ⟨H, δ, st, high, hr⟩ := stable_above h a ht r
    have hb (i : Fin m) : b i ∈ H := by
      simpa only [r, Fin.append_left] using hr (Fin.castAdd k i)
    have hc (i : Fin k) : c i ∈ H := by
      simpa only [r, Fin.append_right] using hr (Fin.natAdd m i)
    refine ⟨δ, st.lt, high, st.limit, st.closed, ?_, ?_⟩
    · intro x y hx hy f
      obtain ⟨z, hz, g⟩ := ref H st.hull hb x ((st.cut x).mp hx).2 ⟨y, f⟩
      exact (st.cut y).mpr ⟨hy, single x z y g f ▸ hz⟩
    · obtain ⟨T, R, B, f⟩ := w.total st.lt
      obtain ⟨τ, t, l, _, _, ht, ins, inj, _⟩ := w.spec st.lt f
      obtain ⟨z, hz, val⟩ := st.trace l (t.trans a.card.1) (st.above ins inj) q
        (fun i => ⟨c i, hc i⟩)
      obtain ⟨u, v, r'⟩ := w.within f
      rw [id]
      exact ⟨_, z, rfl, ⟨T, u, R, v, B, r', f, show z.val ∈ T.val by rw [ht]; exact hz⟩, val⟩

theorem predictor (h : IsSuccLimit β) (hc : sigmaOneCof β < projectum β)
    (hd : projectumCof β = projectum β) :
    ∃ G, Predictor h G := by
  by_cases b : ∃ μ, Previous β μ
  · obtain ⟨μ, a⟩ := b
    exact successor_predictor h a
  · exact ⟨_, limit_predictor h hc hd b⟩

end OrdinalRecursion.Regular

end
