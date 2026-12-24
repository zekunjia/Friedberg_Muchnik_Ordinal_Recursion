module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanEnumeration

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet Pairing

universe u
variable {β : Ordinal.{u}}

theorem closed_cut (h : IsSuccLimit β) (b : alpha < β) {B : ObjRel3 β} (n : Native3 Mem B)
    (t : ∀ x y, Cut ω x → Cut omegaOne y → ∃ z, Cut omegaOne z ∧ B x y z) :
    ∃ γ < omegaOne, IsSuccLimit γ ∧ ∀ x y, Cut ω x → Cut γ y → ∃ z, Cut γ z ∧ B x y z := by
  have u := one_lt_alpha.trans b
  have w := omega_lt_one.trans u
  let R := fun p z => ∃ x y, p = Eval.pair x y ∧ Cut omegaOne z ∧ B x y z
  have r : Native2 Mem R := by
    have x := (Term.last (v := coords (α := Obj β) 2)).lift
    have z := (@Term.coord (Obj β) 2 1).lift.lift
    have eq := (Term.coord (0 : Fin 2)).lift.lift.simple.eq (x.simple_pair .last)
    exact ((SigmaOne.matrix eq).conj ((SigmaOne.matrix (Bounded.cut h u.le z)).conj
      (n.apply x .last z))).ex.ex
  obtain ⟨m, a, e⟩ := r.reflection h
  let c : Fin (m + 2) → Obj β := Fin.cons (point h w) (Fin.cons (point h u) a)
  have cl : ClosedPairs (ω : Ordinal.{u}) := fun _ _ i j => code_lt_omega i j
  obtain ⟨H, hull, seed, c', E, ne, d, s, all⟩ := small_hull_parameters h (uniformization h)
    w isSuccLimit_omega0 cl c
  have hw : point h w ∈ H := c' 0
  have hu : point h u ∈ H := c' (Fin.succ 0)
  have ha (i) : a i ∈ H := c' (Fin.succ (Fin.succ i))
  have small (x : Obj β) (hx : Cut ω x) : x ∈ H := by
    obtain ⟨j, hj, rfl⟩ := (cut_iff h w.le _).mp hx
    exact seed _ ((toZFSet_mem_S isSuccLimit_omega0).mpr hj)
  have down := hull.downward h u omega_lt_one le_rfl (fun _ => greatest_countable h b.le)
    hw small
  obtain ⟨γ, lt, _, cut⟩ := hull.initial_cut h u hu down
  have l := SmallListing.height_lt_cardinal h (uniformization h) hull.height_limit
    (Hull.height_le H h) ((alephL_mem 1).2 _ h u) omega_lt_one
    (omega_lt_alpha.trans_le (alpha_card.le_projectum h b.le)) ne d s all
  have cg : γ < omegaOne := lt.trans l
  refine ⟨γ, cg, hull.cut_limit h omegaOne_limit u cut (cg.trans u), ?_⟩
  intro x y hx hy
  obtain ⟨cy, my⟩ := (cut y).mp hy
  obtain ⟨z, cz, q⟩ := t x y hx cy
  obtain ⟨z', mz, x', y', eq, cz', q'⟩ := e H hull ha _
    (hull.basis.pair_mem (small _ hx) my) ⟨z, x, y, rfl, cz, q⟩
  obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp eq
  exact ⟨z', (cut _).mpr ⟨cz', mz⟩, q'⟩

def Tail (R : ObjRel3 β) (n t z : Obj β) : Prop :=
  ∀ j, Cut omegaOne j → ¬ Mem j z → ∀ k, Mem k t → ¬ R n j k

theorem pressing (h : IsSuccLimit β) (b : alpha < β) {R : ObjRel3 β}
    (n : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {i j k : Γ → Obj β},
      Term v i → Term v j → Term v k → Bounded Mem v (fun w => R (i w) (j w) (k w)))
    (all : ∀ γ, ∀ g : γ < omegaOne, ∃ a k, Cut ω a ∧ Cut (alephL γ) k ∧
      R a (point h (g.trans (one_lt_alpha.trans b))) k) :
    ∃ a, Cut ω a ∧ ∃ ρ < alpha, ∀ t < omegaOne, ∃ j, ∃ e : j < omegaOne, t ≤ j ∧
      ∃ k, Cut ρ k ∧ R a (point h (e.trans (one_lt_alpha.trans b))) k := by
  have u := one_lt_alpha.trans b
  let B := fun a y z => ∃ d, Graph omegaOne alephL y d ∧ Tail R a d z
  have native : Native3 Mem B := by
    have c := @Term.coord (Obj β) 3
    have d := Term.last (v := coords (α := Obj β) 3)
    have j := Term.last (v := Bind (coords (α := Obj β) 3))
    have test := n (c 0).lift.lift.lift j.lift .last
    have tail := Bounded.ball (.param (point h u)) ((Bounded.mem j (c 2).lift.lift).neg.implies
      (.ball d.lift test.neg))
    exact (SigmaOne.matrix (((enumeration h b).bounded (c 1).lift d).conj tail)).ex
  by_contra no
  have total (a y : Obj β) (ca : Cut ω a) (cy : Cut omegaOne y) :
      ∃ z, Cut omegaOne z ∧ B a y z := by
    obtain ⟨δ, hd, rfl⟩ := (cut_iff h u.le y).mp cy
    let d := point h ((alephL_lt.mpr hd).trans b)
    by_contra bad
    apply no
    refine ⟨a, ca, alephL δ, alephL_lt.mpr hd, ?_⟩
    intro t ht
    by_contra miss
    refine bad ⟨point h (ht.trans u), (cut_point h _).mpr ht, d,
      ⟨δ, hd, rfl, rfl⟩, ?_⟩
    intro j cj ge k mk r
    obtain ⟨i, hi, rfl⟩ := (cut_iff h u.le j).mp cj
    exact miss ⟨i, hi, le_of_not_gt ((point_mem h _ _).not.mp ge), k, mk, r⟩
  obtain ⟨γ, g, l, covered⟩ := closed_cut h b native total
  obtain ⟨a, k, ca, ck, r⟩ := all γ g
  obtain ⟨i, hi, rfl⟩ := (cut_iff h ((alephL_lt.mpr g).trans b).le _).mp ck
  obtain ⟨δ, hd, m⟩ := alephL_cofinal l hi
  obtain ⟨z, cz, d, ⟨δ', _, e, f⟩, t⟩ := covered _ (point h (hd.trans (g.trans u)))
    ca ((cut_point h _).mpr hd)
  obtain rfl : δ' = δ := toZFSet_injective e
  have nz : ¬ Mem (point h (g.trans u)) z :=
    fun q => (lt_irrefl γ) ((cut_point h _).mp (cz.of_mem q))
  exact t _ ((cut_point h _).mpr g) nz (point h (hi.trans ((alephL_lt.mpr g).trans b)))
    (show i.toZFSet ∈ d.val by
    rw [← f]; exact toZFSet_mem_toZFSet_iff.mpr m) r

theorem record (h : IsSuccLimit β) (b : alpha < β) {ρ : Ordinal.{u}} (l : ρ < alpha)
    (R : Obj β → Obj β → Prop)
    (n : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {j k : Γ → Obj β},
      Term v j → Term v k → Bounded Mem v (fun w => R (j w) (k w))) :
    ∃ T : Obj β, T.val ∈ S alpha ∧ ∀ j k, RowAt T j k ↔ Cut omegaOne j ∧ Cut ρ k ∧ R j k := by
  let U := point h (one_lt_alpha.trans b)
  let D := point h (l.trans b)
  let Q := fun z => ∃ j, Mem j U ∧ ∃ k, Mem k D ∧ z = Eval.pair j k ∧ R j k
  have q : Bounded Mem (coords 1) (fun w => Q (w 0)) := by
    have z := @Term.coord (Obj β) 1 0
    have j := (Term.last (v := coords (α := Obj β) 1)).lift
    have eq := z.lift.lift.simple.eq (j.simple_pair .last)
    exact (Term.param U).simple.bex ((Term.param D).simple.bex (eq.conj (n j .last)))
  obtain ⟨T, t⟩ := q.separate (p := Q) (productObj U D)
  obtain ⟨i, hi, a⟩ := cofinal (max_lt one_lt_alpha l)
  have c := (alephL_mem i).2.limit (alephL_mem i).1
  refine ⟨T, small (alephL_lt.mpr hi) T.property ?_, fun j k => ?_⟩
  · intro z hz
    obtain ⟨_, j, mj, k, mk, e, _⟩ := (t (objOfMem (y := T) hz)).mp hz
    obtain ⟨u, hu, rfl⟩ := (cut_iff h (one_lt_alpha.trans b).le _).mp mj
    obtain ⟨v, hv, rfl⟩ := (cut_iff h (l.trans b).le _).mp mk
    have eq : z = ZFSet.pair u.toZFSet v.toZFSet := congrArg Subtype.val e
    rw [eq]
    exact pair_mem_S ((toZFSet_mem_S c).mpr (hu.trans (max_lt_iff.mp a).1))
      ((toZFSet_mem_S c).mpr (hv.trans (max_lt_iff.mp a).2))
  · rw [RowAt, t]
    constructor
    · rintro ⟨_, j', mj, k', mk, e, r⟩
      obtain ⟨rfl,rfl⟩ := Eval.pair_eq.mp e
      exact ⟨mj, mk, r⟩
    · rintro ⟨mj, mk, r⟩
      exact ⟨productObj_iff.mpr ⟨j, k, rfl, mj, mk⟩, j, mj, k, mk, rfl, r⟩

end
end OrdinalRecursion.Splitting.Friedman
