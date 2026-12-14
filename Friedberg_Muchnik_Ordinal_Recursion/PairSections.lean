module

public import Friedberg_Muchnik_Ordinal_Recursion.PairSingle
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β κ : Ordinal.{u}} {X Y U V : Obj β}
  {Γ : Type (u+1)} {v : Scope Γ (Obj β)} {a b c : Γ → Obj β}

theorem Simple.of_filter {p : Γ × Obj β → Prop} (ha : Simple v a)
    (hp : Bounded Mem (Bind v) p)
    (eq : ∀ w z, Mem z (b w) ↔ Mem z (a w) ∧ p (w, z)) : Simple v b := by
  intro Δ s f hf q hq
  have t := hp.subst (Subst.bind hf)
  apply ((ha.subst hf).ball (t.implies hq)).congr
  intro w
  exact forall_congr' fun z => by rw [eq, and_imp]

noncomputable def meet (X Y : Obj β) : Obj β :=
  Classical.choose (Bounded.separate (p := fun z => Mem z Y)
    (.mem (.coord 0) (.param Y)) X)

theorem mem_meet : Mem U (meet X Y) ↔ Mem U X ∧ Mem U Y :=
  (Classical.choose_spec (Bounded.separate (p := fun z => Mem z Y)
    (.mem (.coord 0) (.param Y)) X)) U

theorem Simple.meet (ha : Simple v a) (hb : Simple v b) :
    Simple v (fun w => OrdinalRecursion.meet (a w) (b w)) :=
  ha.of_filter (hb.lift.mem_term .last) (fun _ _ => mem_meet)

theorem Simple.longEnough (h : IsSuccLimit β) (l : CofBelow β) (ha : Simple v a) (hb : Simple v b) :
    Bounded Mem v (fun w => OrderType.LongEnough (a w) (b w)) := by
  have q := @Term.coord (Obj β) 2
  refine (OrderType.bounded_longEnough h l (q 0) (q 1)).subst_simple
    (f := fun w => ![a w, b w]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ha
  · exact hb

theorem Simple.index (h : IsSuccLimit β) (l : CofBelow β) (ha : Simple v a)
    (hb : Simple v b) (hc : Simple v c) :
    Bounded Mem v (fun w => OrderType.Index (a w) (b w) (c w)) := by
  have q := @Term.coord (Obj β) 3
  refine (OrderType.bounded_index h l (q 0) (q 1) (q 2)).subst_simple
    (f := fun w => ![a w, b w, c w]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem internal_relation {E : Obj β → Obj β → Prop}
    (b : Bounded Mem (coords 2) (fun w => E (w 0) (w 1)))
    (cover : ∀ x y, E x y → Mem x X ∧ Mem y Y) :
    ∃ H : Obj β, Decision.Clean X Y H ∧ ∀ x y, RowAt H x y ↔ E x y := by
  let A : Obj β := ⟨ZFSet.prod X.val Y.val, (S_rudClosed β).prod X.property Y.property⟩
  let p := fun z => ∃ x, Mem x X ∧ ∃ y, Mem y Y ∧ E x y ∧ z = orderedObj x y
  have t : Bounded Mem (coords 1) (fun w => p (w 0)) := by
    have z := @Term.coord (Obj β) 1 0
    have x := Term.last (v := coords (α := Obj β) 1)
    have body : Bounded Mem (Bind (Bind (coords 1))) (fun w => E w.1.2 w.2) := by
      refine b.subst (f := fun w : ((Fin 1 → Obj β) × Obj β) × Obj β => ![w.1.2, w.2]) ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact x.lift
      · exact .last
    exact (Term.param X).simple.bex ((Term.param Y).simple.bex
      (body.conj (z.lift.lift.simple.eq (x.lift.simple_pair .last))))
  obtain ⟨H, he⟩ := Bounded.separate (p := p) t A
  refine ⟨H, ?_, ?_⟩
  · intro z hz
    obtain ⟨_, x, hx, y, hy, _, eq⟩ := (he _).mp hz
    exact ⟨x, hx, y, hy, eq⟩
  · intro x y
    constructor
    · intro r
      obtain ⟨_, a, _, b, _, g, eq⟩ := (he _).mp r
      obtain ⟨rfl, rfl⟩ := Decision.ordered_eq.mp eq
      exact g
    · intro r
      obtain ⟨hx, hy⟩ := cover x y r
      refine (he _).mpr ⟨?_, x, hx, y, hy, r, rfl⟩
      unfold Mem
      rw [orderedObj_val]
      exact pair_mem_prod.mpr ⟨hx, hy⟩

namespace Addresses

variable (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β)

noncomputable def slice (X r : Obj β) : Obj β :=
  (Bounded.separate (p := fun z => Row h κ z r)
    (bounded_row h l hk (.coord 0) (.param r)) X).choose

theorem mem_slice : Mem U (slice h l hk X V) ↔ Mem U X ∧ Row h κ U V :=
  (Bounded.separate (p := fun z => Row h κ z V)
    (bounded_row h l hk (.coord 0) (.param V)) X).choose_spec U

theorem simple_slice (ha : Simple v a) (hb : Term v b) :
    Simple v (fun w => slice h l hk (a w) (b w)) :=
  ha.of_filter (bounded_row h l hk .last hb.lift) (fun _ _ => mem_slice h l hk)

include l hk

theorem row_unique {y a b : Obj β} (u : Row h κ y a) (v : Row h κ y b) : a = b := by
  obtain ⟨i, _, ei, _, _, _, _, et⟩ := (row_iff h l hk).mp u
  obtain ⟨j, _, ej, _, _, _, _, eu⟩ := (row_iff h l hk).mp v
  have ij := (address_inj.mp (toZFSet_injective (et.trans eu.symm))).2.1
  subst j
  exact Subtype.ext (ei.symm.trans ej)

theorem layer_unique {y a b : Obj β} (u : Layer h κ y a) (v : Layer h κ y b) : a = b := by
  obtain ⟨i, _, ei, _, _, _, _, et⟩ := (layer_iff h l hk).mp u
  obtain ⟨j, _, ej, _, _, _, _, eu⟩ := (layer_iff h l hk).mp v
  have ij := (address_inj.mp (toZFSet_injective (et.trans eu.symm))).1
  subst j
  exact Subtype.ext (ei.symm.trans ej)

theorem no_zero : ¬Domain h κ (zeroObj h) := by
  intro d
  obtain ⟨t, _, r, _, x, _, e⟩ := (domain_iff h l hk).mp d
  have eq : address t r x = 0 := toZFSet_injective e
  have := (tag_le t r x).trans_eq eq
  exact (by decide : ¬ (2 : ℕ) ≤ 0) (by exact_mod_cast this)

theorem no_one : ¬Domain h κ (oneObj h) := by
  intro d
  obtain ⟨t, _, r, _, x, _, e⟩ := (domain_iff h l hk).mp d
  have eq : address t r x = succ 0 := toZFSet_injective e
  rw [succ_eq_add_one, zero_add] at eq
  have := (tag_le t r x).trans_eq eq
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (by exact_mod_cast this)

theorem layer_graph :
    ∃ H, Decision.Clean (point h (l.proper h)) (point h (l.1.trans (l.proper h))) H ∧
      ∀ x y, RowAt H x y ↔ Layer h κ x y :=
  internal_relation (bounded_layer h l hk (.coord 0) (.coord 1))
    (fun _ y e => ⟨within h l hk ⟨y, e.1, e⟩, e.1⟩)

theorem row_graph :
    ∃ H, Decision.Clean (point h (l.proper h)) (point h (hk.trans_lt (l.proper h))) H ∧
      ∀ x y, RowAt H x y ↔ Row h κ x y := by
  apply internal_relation (bounded_row h l hk (.coord 0) (.coord 1))
  rintro x y ⟨hy, t, ht, e⟩
  exact ⟨within h l hk ⟨t, ht, ht, y, hy, e⟩, hy⟩

end Addresses

end

end OrdinalRecursion
