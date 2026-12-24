module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.HighDisplaySpec
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TameStages

@[expose] public section

namespace OrdinalRecursion.Splitting.HighDisplay

open Ordinal Order Eval High

universe u
variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {p : Γ → Obj β} {A b : Obj β}

theorem simple_parts (t : Simple v p) : Simple v (fun w => parts (p w)) := by
  have e : (fun w => parts (p w)) =
      fun w => (RudExpr.union₀ (.union₀ (.var 0))).evalObj ![p w] := by
    funext w
    apply Subtype.ext
    simp [RudExpr.evalObj, parts, RudExpr.eval]
  rw [e]
  exact unary _ t

theorem simple_dom (h : IsSuccLimit β) (t : Simple v p) :
    Simple v (fun w => dom h (p w)) := by
  have a := Term.last (v := v)
  have b := simple_parts t
  exact Long.simple_select h (P := fun w i =>
    ∃ x, Mem x (parts (p w)) ∧ RowAt (p w) i x) b
    (b.lift.bex ((simple_pair a.lift.simple Term.last.simple).mem t.lift.lift))

theorem simple_ran (h : IsSuccLimit β) (t : Simple v p) :
    Simple v (fun w => ran h (p w)) := by
  have a := Term.last (v := v)
  have b := simple_parts t
  exact Long.simple_select h (P := fun w x =>
    ∃ i, Mem i (parts (p w)) ∧ RowAt (p w) i x) b
    (b.lift.bex ((simple_pair Term.last.simple a.lift.simple).mem t.lift.lift))

theorem small_of_rows (h : IsSuccLimit β) (c : Cut (projectum β) b)
    (rows : ∀ z, Mem z A → ∃ i x, z = pair i x)
    (sub : ∀ i x, RowAt A i x → Mem i b)
    (fn : ∀ i x y, RowAt A i x → RowAt A i y → x = y) :
    Small A ∧ Small (dom h A) ∧ Small (ran h A) := by
  have t := @Term.coord (Obj β) 2
  have d := Bounded.mem (R := Mem) (t 0) (.param A)
  have b₁ := Bounded.mem (R := Mem) (t 1) (.param b)
  let P z i := Mem z A ∧ Mem i b ∧ fst z = i
  have bp : Bounded Mem (coords 2) (fun w => P (w 0) (w 1)) :=
    d.conj (b₁.conj ((simple_fst (t 0).simple).eq (t 1).simple))
  obtain ⟨G, _, q⟩ := internal_relation (E := P) (X := A) (Y := b) bp
    (fun _ _ e => ⟨e.1, e.2.1⟩)
  let D := dom h A
  have incl : Included D b := by
    intro i m
    obtain ⟨x, r⟩ := (mem_dom h).mp m
    exact sub _ _ r
  let Q z i := Mem z D ∧ z = i
  have bq : Bounded Mem (coords 2) (fun w => Q (w 0) (w 1)) :=
    (Bounded.mem (t 0) (.param D)).conj (.eq (t 0) (t 1))
  obtain ⟨H, _, r⟩ := internal_relation (E := Q) (X := D) (Y := b) bq
    (fun _ _ e => ⟨e.1, e.2 ▸ incl _ e.1⟩)
  let R x i := Mem x (ran h A) ∧ Mem i b ∧ RowAt A i x ∧ ∀ j, Mem j i → ¬ RowAt A j x
  have br : Bounded Mem (coords 2) (fun w => R (w 0) (w 1)) :=
    (Bounded.mem (t 0) (.param (ran h A))).conj (b₁.conj
      ((Bounded.rowAt (.param A) (t 1) (t 0)).conj
        (.ball (t 1) (Bounded.rowAt (.param A) .last (t 0).lift).neg)))
  obtain ⟨K, _, s⟩ := internal_relation (E := R) (X := ran h A) (Y := b) br
    (fun _ _ e => ⟨e.1, e.2.1⟩)
  refine ⟨⟨b, G, c, ?_, ?_⟩, ⟨b, H, c, ?_, ?_⟩, ⟨b, K, c, ?_, ?_⟩⟩
  · intro z m
    obtain ⟨i, x, rfl⟩ := rows z m
    exact ⟨i, sub i x m, (q _ _).mpr ⟨m, sub i x m, fst_pair _ _⟩⟩
  · intro z m w n i _ j _ a e
    obtain ⟨k, x, rfl⟩ := rows z m
    obtain ⟨l, y, rfl⟩ := rows w n
    rw [← ((q _ _).mp a).2.2, ← ((q _ _).mp e).2.2, fst_pair, fst_pair]
    exact ⟨fun p => (pair_eq.mp p).1, fun p => by
      subst l
      exact pair_eq.mpr ⟨rfl, fn _ _ _ m n⟩⟩
  · exact fun i m => ⟨i, incl _ m, (r _ _).mpr ⟨m, rfl⟩⟩
  · intro i _ j _ k _ l _ a e
    rw [((r _ _).mp a).2, ((r _ _).mp e).2]
  · intro x m
    obtain ⟨i, a, f⟩ := (InvImage.wf (fun i : Obj β => i.val) ZFSet.mem_wf).has_min
      {i | RowAt A i x} ((mem_ran h).mp m)
    exact ⟨i, sub i x a, (s _ _).mpr ⟨m, sub i x a, a, fun j e u => f j u e⟩⟩
  · intro x _ y _ i u j w a e
    obtain ⟨_, _, g, l⟩ := (s _ _).mp a
    obtain ⟨_, _, p, k⟩ := (s _ _).mp e
    constructor
    · rintro rfl
      rcases Tame.compare (Tame.earlier u c) (Tame.earlier w c) with m|m|m
      · exact (k _ m g).elim
      · exact m
      · exact (l _ m p).elim
    · rintro rfl
      exact fn _ _ _ g p

end OrdinalRecursion.Splitting.HighDisplay
