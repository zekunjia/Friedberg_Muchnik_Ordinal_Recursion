module

public import Friedberg_Muchnik_Ordinal_Recursion.Hull.CarrierCollapse
public import Friedberg_Muchnik_Ordinal_Recursion.Definability.NormalForm

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β γ μ δ : Ordinal.{u}} {E : Obj γ → Obj γ → Prop}

theorem StrictGraph.bounded_raised (h : IsSuccLimit β) (l : IsSuccLimit γ) (hg : γ < β)
    (n : StrictGraph Mem E) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y : Γ → Obj β}
    (hx : Term v x) (hy : Term v y) :
    Bounded Mem v (fun w => Raised E (x w) (y w)) := by
  obtain ⟨Q, q, e⟩ := n.rejection l
  let R := fun x p => ∃ y z, p = Eval.pair y z ∧ Q x y z
  have nr : Native2 Mem R := by
    have y := Term.last (v := coords (α := Obj γ) 2)
    have eq := (Term.coord (1 : Fin 2)).lift.lift.simple.eq (y.lift.simple_pair .last)
    exact ((SigmaOne.matrix eq).conj (q.apply (Term.coord 0).lift.lift y.lift .last)).ex.ex
  let T : Obj β := ⟨S γ, by rw [← C_eq_S l]; exact (C_mem_S h).mpr hg⟩
  have z := Term.last (v := v)
  have eq := (Term.last (v := Bind v)).simple.eq (hy.lift.lift.simple_pair z.lift)
  have test := eq.conj (nr.bounded_raised h l hg hx.lift.lift .last).neg
  apply ((Bounded.mem hx (.param T)).conj ((Bounded.mem hy (.param T)).conj
    ((Term.param T).simple.bex ((Term.param T).simple.bex test)))).congr
  intro w
  constructor
  · rintro ⟨a, b, z, c, p, _, ep, no⟩
    let X : Obj γ := ⟨(x w).val, a⟩
    let Y : Obj γ := ⟨(y w).val, b⟩
    let Z : Obj γ := ⟨z.val, c⟩
    refine ⟨X, Y, rfl, rfl, (e X Y).mpr ⟨Z, ?_⟩⟩
    intro r
    apply no
    refine ⟨X, Eval.pair Y Z, rfl, ?_, Y, Z, rfl, r⟩
    exact congrArg Subtype.val (show Eval.pair (y w) z = p from ep.symm)
  · rintro ⟨X, Y, ex, ey, r⟩
    obtain ⟨Z, nz⟩ := (e X Y).mp r
    let z : Obj β := ⟨Z.val, S_mono hg.le Z.property⟩
    let p : Obj β := ⟨(Eval.pair Y Z).val, S_mono hg.le (Eval.pair Y Z).property⟩
    refine ⟨show (x w).val ∈ S γ by rw [← ex]; exact X.property,
      show (y w).val ∈ S γ by rw [← ey]; exact Y.property, z, Z.property,
      p, (Eval.pair Y Z).property, ?_, ?_⟩
    · change p = Eval.pair (y w) z
      apply Subtype.ext
      exact pair_inj.mpr ⟨ey, rfl⟩
    · rintro ⟨a, c, ea, ec, y', z', rfl, t⟩
      obtain rfl := show a = X from Subtype.ext (ea.trans ex.symm)
      obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp (show Eval.pair y' z' = Eval.pair Y Z from
        Subtype.ext ec)
      exact nz t

theorem StrictList.internal_target (h : IsSuccLimit β) (l : IsSuccLimit γ) (hg : γ < β)
    (p : StrictList γ μ) : InternalTarget β γ μ := by
  obtain ⟨b, E, n, t⟩ := p
  have hm := b.trans_lt hg
  open SmallListing in
    refine ⟨least E μ, InternalMap.of_bounded h hg hm
      (fun _ hi => (least_spec l t.domain t.onto hi).1) ?_, ?_⟩
  · intro Γ v x y hx hy
    exact ((Bounded.cut h hg.le hx).conj ((Bounded.cut h hm.le hy).conj
      ((n.bounded_raised h l hg hy hx).conj
        (.ball hy (n.bounded_raised h l hg .last hx.lift).neg)))).congr
      (fun w => SmallListing.least_graph h l hm t.domain t.onto (x w) (y w))
  · intro i hi j hj eq
    obtain ⟨_, k, a, ek, ea, he⟩ := SmallListing.least_spec l t.domain t.onto hi
    obtain ⟨_, k', b, ek', eb, he'⟩ := SmallListing.least_spec l t.domain t.onto hj
    rw [eq] at ek
    obtain rfl := show k = k' from Subtype.ext (ek.trans ek'.symm)
    obtain rfl := t.single _ _ _ he he'
    exact toZFSet_injective (ea.symm.trans eb)

theorem StrictGraph.internal_map (h : IsSuccLimit β) (l : IsSuccLimit γ) (hg : γ < β)
    {f : Ordinal.{u} → Ordinal.{u}} (hd : δ ≤ γ) (hm : μ ≤ γ) (r : ∀ i < δ, f i < μ)
    (n : StrictGraph (@Mem γ) (Graph δ f)) : InternalMap β δ μ f := by
  apply InternalMap.of_bounded h (hd.trans_lt hg) (hm.trans_lt hg) r
  intro Γ v x y hx hy
  apply (n.bounded_raised h l hg hx hy).congr
  intro w
  constructor
  · rintro ⟨a, b, ax, by', i, hi, ia, fb⟩
    exact ⟨i, hi, ia.trans ax, fb.trans by'⟩
  · rintro ⟨i, hi, ix, fy⟩
    exact ⟨point l (hi.trans_le hd), point l ((r i hi).trans_le hm),
      ix, fy, i, hi, rfl, rfl⟩

end
end OrdinalRecursion
