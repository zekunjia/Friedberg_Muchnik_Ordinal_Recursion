module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Display
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PartialBoundCofinal
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.PredictionClub

@[expose] public section

namespace OrdinalRecursion.Splitting.RegularBatch

open Ordinal Order ZFSet High Long Pairing

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {P : Obj β → Obj β → Prop}

theorem regular_bounds (h : IsSuccLimit β) (hd : projectumCof β = projectum β)
    (s : kappa β < theta β) : ∃ u f, Bounds β u f := by
  obtain ⟨f, m, mono, cof⟩ := PartialBound.increasing_cofinal h
  have t : Increasing β (kappa β) (projectum β) f := ⟨m, mono, cof⟩
  have p := theta_le h (names h)
  by_cases e : theta β = projectum β
  · refine ⟨f, f, t, m, fun i hi => (m.maps i hi).le.trans_eq e.symm, mono, ?_,
      fun a => ((Prediction.theta_lt h s a).ne e).elim,
      fun _ i hi => (m.maps i hi).trans_eq hd.symm⟩
    intro j hj
    obtain ⟨i, hi, r⟩ := cof _ ((projectum_limit h).succ_lt (hj.trans_eq e))
    exact ⟨i, hi, succ_le_iff.mp r⟩
  have lt := p.lt_of_ne e
  have u : StrictMap β (kappa β) (projectum β) (fun _ => theta β) := by
    refine ⟨m.dom, m.cod, fun _ _ => lt, SigmaOne.strict (.matrix ?_)⟩
    have r := Bounded.cut h m.dom (@Term.coord (Obj β) 2 0)
    refine (r.conj (.eq (.coord 1) (.param (point h (lt.trans_le m.cod))))).congr ?_
    intro w
    constructor
    · rintro ⟨hx, hy⟩
      obtain ⟨i, hi, e⟩ := mem_toZFSet_iff.mp hx
      exact ⟨i, hi, e, congrArg Subtype.val hy.symm⟩
    · rintro ⟨i, hi, t, w⟩
      exact ⟨mem_toZFSet_iff.mpr ⟨i, hi, t⟩, Subtype.ext w.symm⟩
  exact ⟨_, f, t, u, fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl,
    fun _ t => ⟨0, (kappa_limit h).pos, t⟩, fun _ _ _ => rfl, fun _ _ _ => lt.trans_eq hd.symm⟩

theorem regular_certificate (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (n : StrictGraph Mem P) :
    ∃ B D, ValueCertificate P B D ∧ ∀ k x y, D k x → D k y → x = y := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨E, e⟩ := presentation h l.le
  obtain ⟨C, t, ok, u⟩ := strict_select h n
  let B := fun x k => ¬ Cut (projectum β) k ∨ ∃ y, E k y ∧ ¬ C x y
  let D := fun k y => ∃ w, E k w ∧ High.fst w = y
  have v := @Term.coord (Obj β) 2
  have nb : Native2 Mem B := (SigmaOne.matrix (Bounded.cut h (projectum_le h) (v 1)).neg).disj
    ((e.native.apply (v 1).lift .last).conj (t.apply (v 0).lift .last)).ex
  have nd : Native2 Mem D := ((e.native.apply (v 0).lift .last).conj
    (.matrix ((simple_fst Term.last.simple).eq (v 1).lift.simple))).ex
  have atE (x k w) (g : E k w) : ¬ B x k ↔ C x w := by
    constructor
    · exact fun no => Classical.byContradiction fun a => no (.inr ⟨_, g, a⟩)
    · rintro yes (out | ⟨z, gz, no⟩)
      · exact out (e.list.domain _ _ g)
      · exact no (e.list.single k w z g gz ▸ yes)
  have code (x k) (a : ¬ B x k) : Cut (projectum β) k :=
    Classical.byContradiction fun b => a (.inl b)
  refine ⟨B, D, ⟨nb, nd, code, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨w, hw, uw⟩ := u x hx
    obtain ⟨i, hi, ui⟩ := e.inverse w
    refine ⟨i, (atE x i w hi).2 hw, ?_⟩
    intro k hk
    obtain ⟨y, hy, _⟩ := e.total k (code x k hk)
    have eq := uw y ((atE _ _ _ hy).1 hk)
    exact ui k (eq ▸ hy)
  · intro x k hk
    obtain ⟨w, gw, _⟩ := e.total k (code x k hk)
    exact ⟨_, w, gw, rfl⟩
  · rintro x k y hk ⟨w, gw, rfl⟩
    exact ok x w ((atE x k w gw).mp hk)
  · rintro k x y ⟨w, gw, rfl⟩ ⟨v, gv, rfl⟩
    exact congrArg High.fst (e.list.single k w v gw gv)

theorem rectangle_small (h : IsSuccLimit β) {X Y : Obj β}
    (x : Cut (projectum β) X) (y : Cut (projectum β) Y) : Small (productObj X Y) := by
  obtain ⟨δ, hd, rfl⟩ := (cut_iff h (projectum_le h) X).mp x
  obtain ⟨η, he, rfl⟩ := (cut_iff h (projectum_le h) Y).mp y
  obtain ⟨H, inj⟩ := rectangle_table h hd he
  exact ⟨_, H, (cut_point h _).mpr (code_lt_projectum h hd he), inj⟩

theorem regular_table_total (h : IsSuccLimit β) (n : Native2 Mem P)
    {X Y : Obj β} (x : Cut (projectum β) X) (y : Cut (projectum β) Y) :
    ∃ T, Table false P X Y T := by
  have a : Native1 Mem (Packed P (ops h).empty) :=
    (packed_native n).apply (.param (ops h).empty) (.coord 0)
  obtain ⟨V, v⟩ := Small.trace h (rectangle_small h x y) a
  refine ⟨remove (productObj X Y) V, (table_iff h _ _ _ _ _).mpr fun z => ?_⟩
  rw [mem_remove, ← v]
  exact and_congr_right fun m => not_congr (and_iff_right m)

theorem regular_table_strict (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (n : Native2 Mem P) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {U R T : Γ → Obj β}
    (hu : Term v U) (hr : Term v R) (ht : Term v T) :
    SigmaTwo Mem v (fun w => Cut (projectum β) (U w) ∧ Cut (projectum β) (R w) ∧
      Table false P (U w) (R w) (T w)) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have a : Native2 Mem (fun a z => Mem z a ∨ Packed P (ops h).empty z) :=
    (SigmaOne.matrix (.mem (.coord 1) (.coord 0))).disj
      ((packed_native n).apply (.param (ops h).empty) (.coord 1))
  have q := (strict_small_rows h l a).apply ht.lift .last
  have r := (simple_product hu.lift.simple hr.lift.simple).eq Term.last.simple
  have u := Bounded.cut h (projectum_le h) hu
  have s := Bounded.cut h (projectum_le h) hr
  have sub := bounded_included ht.simple (simple_product hu.simple hr.simple)
  have rej := ((SigmaOne.matrix (.mem Term.last ht.lift)).conj
    ((packed_native n).apply (.param (ops h).empty) .last)).ex
  refine ((SigmaOne.strict (.matrix u)).conj ((SigmaOne.strict (.matrix s)).conj
    ((SigmaOne.strict (.matrix sub)).conj ((SigmaTwo.rejection rej).conj
      ((SigmaOne.strict (.matrix r)).conj q).ex)))).congr ?_
  intro w
  apply and_congr_right
  intro x
  apply and_congr_right
  intro y
  rw [table_iff h]
  constructor
  · rintro ⟨sub, neg, W, eq, _, pos⟩ z
    change productObj (U w) (R w) = W at eq
    subst W
    exact ⟨fun m => ⟨sub z m, fun o => neg ⟨z, m, o⟩⟩, fun m =>
      (pos z m.1).resolve_right m.2⟩
  · intro he
    refine ⟨fun z m => ((he z).mp m).1, ?_, _, rfl, rectangle_small h x y, ?_⟩
    · rintro ⟨z, m, o⟩
      exact ((he z).mp m).2 o
    · intro z m
      exact or_iff_not_imp_right.mpr fun no => (he z).mpr ⟨m, no⟩

theorem regular_displays (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
    (hd : projectumCof β = projectum β) (s : kappa β < theta β) :
    Nonempty (Displays h) := by
  obtain ⟨u, f, t⟩ := regular_bounds h hd s
  obtain ⟨_, E, n, m⟩ := theta_spec h (names h)
  obtain ⟨B, D, c, sing⟩ := regular_certificate h l n
  have q (j : StrictCofinalityIndex β) := regular_table_total h c.bad
    ((cut_point h ((t.graph.maps _ j.property).trans_le (projectum_le h))).mpr
      (t.graph.maps _ j.property))
    ((cut_point h ((t.cert.graph.maps _ j.property).trans_le (projectum_le h))).mpr
      (t.cert.graph.maps _ j.property))
  exact ⟨⟨u, f, t, E, B, D, m, n, c, sing, fun j => (q j).choose, fun j => (q j).choose_spec⟩⟩

theorem regular_at_strict (d : Displays h) (l : sigmaOneCof β < projectum β)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {n U T : Γ → Obj β}
    (hn : Term v n) (hu : Term v U) (ht : Term v T) :
    SigmaTwo Mem v (fun w => d.At (n w) (U w) (T w)) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have r := regular_table_strict h l d.cert.bad hu.lift Term.last ht.lift
  refine ((d.bounds.graph.strict.apply hn.lift hu.lift).conj
    ((d.bounds.cert.graph.strict.apply hn.lift .last).conj r)).ex.congr ?_
  intro w
  apply exists_congr
  intro R
  apply and_congr_right
  intro e
  apply and_congr_right
  intro g
  obtain ⟨i, t, _, a⟩ := e
  obtain ⟨j, b, _, c⟩ := g
  have m : Cut (projectum β) (U w) := mem_toZFSet_iff.mpr ⟨_, d.bounds.graph.maps i t, a⟩
  have q : Cut (projectum β) R := mem_toZFSet_iff.mpr ⟨_, d.bounds.cert.graph.maps j b, c⟩
  exact (and_iff_right m).trans (and_iff_right q)

end OrdinalRecursion.Splitting.RegularBatch
