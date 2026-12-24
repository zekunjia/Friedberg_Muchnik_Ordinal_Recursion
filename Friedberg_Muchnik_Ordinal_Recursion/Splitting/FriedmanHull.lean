module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanEnumeration

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet Pairing StageListing GeneratedHull

universe u
variable {μ : Ordinal.{u}} {m : ℕ}

def initial (E : Obj height.{u} → Obj height → Prop) (μ : Ordinal.{u}) :
    Set (Obj height) := {x | ∃ k, Cut μ k ∧ E k x}

theorem listed_hulls (a : Fin m → Obj height.{u}) :
    ∃ E, Native2 Mem E ∧ (∀ k x y, E k x → E k y → x = y) ∧
      ∀ μ < alpha, ω ≤ μ → AlephOmega.LCardinal μ →
        Hull (initial E μ) ∧ (∀ x : Obj height, x.val ∈ S μ → x ∈ initial E μ) ∧
          ∀ i, a i ∈ initial E μ := by
  obtain ⟨P, p, r⟩ := search_selector limit.{u} (uniformization limit)
  have cl : ClosedPairs alpha.{u} :=
    fun _ _ => code_lt_cardinal limit (alpha_card _ limit proper) omega_lt_alpha.le
  let c := pairingCodes limit alpha_limit proper.le cl
  let L := instructions limit (NativeMap.identity limit proper.le) (fun _ _ _ _ e => e) p a
  obtain ⟨e, eq⟩ := binary_fixed limit (L.native_rules limit c)
  let E := fun k z => SectionOfCode limit e (Eval.pair k z)
  refine ⟨E, Language.query limit (.param e) (.coord 0) (.coord 1),
    L.unique limit c eq, ?_⟩
  intro μ b w card
  have l := card.limit w
  have t := b.trans proper
  have sq := squareClosed_cardinal limit (card _ limit t) w
  have pointwise (i : Fin (8 + m)) (x y z : Obj height.{u}) (hx : x ∈ initial E μ)
      (hy : y ∈ initial E μ) (q : L.call i x y z) : z ∈ initial E μ := by
    obtain ⟨j, hj, jx⟩ := hx
    obtain ⟨k, hk, ky⟩ := hy
    obtain ⟨s, hs, rfl⟩ := (cut_iff limit t.le _).mp hj
    obtain ⟨u, hu, rfl⟩ := (cut_iff limit t.le _).mp hk
    have v := sq _ hs _ hu
    have ne : (0 : Ordinal.{u}) < (↑(i.val + 1) : Ordinal.{u}) := by exact_mod_cast Nat.succ_pos _
    have d := sq _ v _ ((natCast_lt_omega0 (i.val + 1)).trans_le w)
    have less := (left_le (code s u) 0).trans_lt (code_strictMono_right (code s u) ne)
    let k := point limit (d.trans t)
    exact ⟨k, (cut_point limit _).mpr d, (eq k z).mpr
      ⟨(cut_point limit _).mpr (d.trans b), .inr ⟨i, point limit (v.trans t), _, _, x, y,
        (decode_point limit _ _ _).mpr rfl, (decode_point limit _ _ _).mpr rfl,
        (point_mem limit _ _).mpr ((left_le _ _).trans_lt less),
        (point_mem limit _ _).mpr ((right_le _ _).trans_lt less), jx, ky, q⟩⟩⟩
  have basis : BasisClosed (initial E μ) := by
    intro i x y hx hy
    apply pointwise (Fin.castAdd m i.succ) x y _ hx hy
    change Extra P a _ _ _ _
    rw [extra_left]
    rfl
  have seed : ∀ x : Obj height, x.val ∈ S μ → x ∈ initial E μ := by
    apply basis.contains_level l
    intro ν hn
    let z := point limit (hn.trans t)
    let X := fine limit (hn.trans t)
    have v := sq _ hn 0 l.pos
    let k := point limit (v.trans t)
    have load : L.load z X := (load_iff limit proper.le _ _).mpr ⟨ν, hn.trans b, rfl, rfl⟩
    have split : c.split k z (Eval.tag limit 0) := by
      change Decode k z (Eval.tag limit 0)
      unfold Eval.tag
      simp only [Nat.cast_zero]
      exact (decode_point limit _ _ _).mpr rfl
    exact ⟨X, ⟨k, (cut_point limit _).mpr v, (eq k X).mpr
      ⟨(cut_point limit _).mpr (v.trans b), .inl ⟨z, split, load⟩⟩⟩, rfl⟩
  have empty : (ops limit).empty ∈ initial E μ := seed _ (empty_mem_S l)
  refine ⟨Hull.of_search limit ⟨_, empty⟩ basis ?_, seed, ?_⟩
  · intro x hx g
    obtain ⟨y, u, v⟩ := r x g
    refine ⟨y, pointwise (Fin.castAdd m 0) x x y hx hx ?_, v⟩
    change Extra P a (Fin.castAdd m 0) x x y
    rw [extra_left]
    exact u
  · intro i
    apply pointwise (Fin.natAdd 8 i) _ _ _ empty empty
    change Extra P a _ _ _ _
    rw [extra_right]

def Exact (X : Obj height.{u} → Prop) (D T : Obj height.{u}) : Prop :=
  ∀ x, Mem x T ↔ Mem x D ∧ X x

def Agrees (X : Obj height.{u} → Prop) (D T : Obj height.{u}) : Prop :=
  ∀ x, Mem x D → (Mem x T ↔ X x)

theorem Exact.unique {X : Obj height.{u} → Prop} {D T U}
    (t : Exact X D T) (s : Exact X D U) : T = U :=
  obj_ext fun x => (t x).trans (s x).symm

theorem exact_exists {X : Obj height.{u} → Prop} (n : Native1 Mem X) (b : μ < alpha) :
    ∃ T, Exact X (point limit (b.trans proper)) T := by
  obtain ⟨T, t⟩ := native_trace limit cof_below (b.trans_eq projectum_eq.symm) n
  exact ⟨T, fun x => (t x).symm⟩

open MatrixTest

theorem collapsed_trace {ρ : Ordinal.{u}} (l : IsSuccLimit ρ) (a : ρ < height)
    (b : μ < ρ) (v : IsSuccLimit μ) {H : Set (Obj height.{u})} (h : Hull H)
    (seed : ∀ z : Obj height, z.val ∈ S μ → z ∈ H)
    (e : RudExpr (m + 3)) (p : Fin m → Obj height.{u}) (c : ∀ i, p i ∈ H)
    (lt : Hull.height H < ρ) {T : Obj height.{u}}
    (t : Exact (fun x => Holds e p x x) (point limit (b.trans a)) T) :
    T.val ∈ S ρ := by
  let f := h.projection limit
  let q := fun i => f ⟨p i, c i⟩
  let R := Holds e q
  have n := (MatrixTest.native h.height_limit e q).bounded_raised l h.height_limit lt
    (@Term.coord (Obj ρ) 1 0) (.coord 0)
  obtain ⟨U, u⟩ := Bounded.separate (p := fun x => Raised R x x) n (point l b)
  have eq : T.val = U.val := by
    have same (x : ZFSet.{u}) (cx : x ∈ μ.toZFSet) :
        x ∈ T.val ↔ x ∈ U.val := by
      obtain ⟨i, hi, rfl⟩ := mem_toZFSet_iff.mp cx
      let z := point limit (hi.trans (b.trans a))
      let z' := point l (hi.trans b)
      obtain ⟨hz, fx⟩ := Hull.fixed_base (H := H) (S_transitive μ) seed z
        ((toZFSet_mem_S v).mpr hi)
      let x : H := ⟨z, hz⟩
      have transfer := MatrixTest.collapse_iff h e (fun i => ⟨p i, c i⟩) x x f
        (fun _ => rfl) (h.projection_surjective limit)
      change Mem z T ↔ Mem z' U
      rw [t, u, and_iff_right ((point_mem limit _ _).mpr hi),
        and_iff_right ((point_mem l _ _).mpr hi)]
      refine transfer.trans ?_
      constructor
      · exact fun r => ⟨f x, f x, fx, fx, r⟩
      · rintro ⟨y, w, ey, ew, r⟩
        obtain rfl := show y = f x from Subtype.ext (ey.trans fx.symm)
        obtain rfl := show w = f x from Subtype.ext (ew.trans fx.symm)
        exact r
    ext x
    constructor
    · intro hx
      exact (same x ((t (objOfMem (y := T) hx)).mp hx).1).mp hx
    · intro hx
      exact (same x ((u (objOfMem (y := U) hx)).mp hx).1).mpr hx
  rw [eq]
  exact U.property

theorem hull_comparison {Y : Obj height.{u} → Prop} (n : Native1 Mem Y) :
    ∃ E, Native2 Mem E ∧ (∀ k x y, E k x → E k y → x = y) ∧
      ∀ μ, ∀ b : μ < alpha, ω ≤ μ → AlephOmega.LCardinal μ →
      ∀ X W T, Exact X (point limit (b.trans proper)) W →
        Exact Y (point limit (b.trans proper)) T →
      (∃ k y, Cut μ k ∧ E k y ∧ Agrees X (point limit (b.trans proper)) y) ∨
        ∀ ρ < height, IsSuccLimit ρ → μ < ρ → W.val ∈ S ρ → T.val ∈ S ρ := by
  have r : Native2 Mem (fun x _ => Y x) := n.apply (.coord 0)
  obtain ⟨m, e, p, eq⟩ := represent limit r
  obtain ⟨E, a, s, gen⟩ := listed_hulls p
  refine ⟨E, a, s, ?_⟩
  intro μ b w card X W T t u
  obtain ⟨h, seed, c⟩ := gen μ b w card
  have l := card.limit w
  by_cases low : W.val ∈ Hull.collapsed (initial E μ)
  · obtain ⟨y, ey⟩ := mem_range.mp low
    obtain ⟨k, ck, g⟩ := y.property
    refine .inl ⟨k, y.val, ck, g, ?_⟩
    intro x mx
    obtain ⟨i, hi, rfl⟩ := (cut_iff limit (b.trans proper).le _).mp mx
    obtain ⟨hx, fx⟩ := Hull.fixed_base (H := initial E μ) (S_transitive μ) seed
      (point limit (hi.trans (b.trans proper))) ((toZFSet_mem_S l).mpr hi)
    have comp := h.collapse_mem_iff (x := ⟨_, hx⟩) (y := y)
    rw [ey, fx] at comp
    exact comp.symm.trans ((t _).trans (and_iff_right ((point_mem limit _ _).mpr hi)))
  · right
    intro ρ a l' lt z
    rw [h.condensation limit] at low
    have gap := lt_of_not_ge fun ge => low (S_mono ge z)
    apply collapsed_trace l' a lt l h seed e p c gap
    exact fun x => (u x).trans (and_congr_right fun _ =>
      show Y x ↔ Holds e p x x from iff_of_eq (congrFun (congrFun eq x) x))

end
end OrdinalRecursion.Splitting.Friedman
