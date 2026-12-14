module

public import Friedberg_Muchnik_Ordinal_Recursion.JensenGraphs
public import Friedberg_Muchnik_Ordinal_Recursion.JensenSeparation
public import Friedberg_Muchnik_Ordinal_Recursion.Tables
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion

@[expose] public section

universe u

variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {p : Γ → Prop} {E : Obj β → Obj β → Obj β → Obj β → Prop}

theorem SigmaOne.packed (h : Order.IsSuccLimit β) (n : SigmaOne Mem v p) :
    ∃ q : Γ × Obj β → Prop, Bounded Mem (Bind v) q ∧ ∀ w, p w ↔ ∃ z, q (w, z) := by
  induction n with
  | @matrix Γ v p hp =>
    refine ⟨fun w => p w.1, hp.subst (f := Prod.fst) (fun ht => .var (.prev ht)), ?_⟩
    exact fun _ => ⟨fun hx => ⟨(ops h).empty, hx⟩, fun ⟨_, hx⟩ => hx⟩
  | @ex Γ v p _ ih =>
    obtain ⟨q, hq, he⟩ := ih
    have hs : Subst v (Bind v) Prod.fst := fun ht => .var (.prev ht)
    have hb := hq.subst (Subst.bind (Subst.bind hs))
    have hz := (Term.last (v := v)).simple.bex ((Term.last (v := v)).lift.simple.bex hb)
    refine ⟨_, hz, ?_⟩
    intro w
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := (he (w, a)).mp ha
      let z : Obj β := ⟨{a.val, b.val}, (S_rudClosed β).upair a.property b.property⟩
      have ha' : Mem a z := ZFSet.mem_pair.mpr (.inl rfl)
      have hb' : Mem b z := ZFSet.mem_pair.mpr (.inr rfl)
      exact ⟨z, a, ha', b, hb', hb⟩
    · rintro ⟨_, a, _, b, _, hb⟩
      exact ⟨a, (he (w, a)).mpr ⟨b, hb⟩⟩

theorem Native4.packed (h : Order.IsSuccLimit β) (n : Native4 Mem E) :
    ∃ p : (Fin 5 → Obj β) → Prop, Bounded Mem (coords 5) p ∧
      ∀ a b c d, E a b c d ↔ ∃ w, p ![a, b, c, d, w] := by
  obtain ⟨p, hp, he⟩ := SigmaOne.packed h n
  let f := fun w : Fin 5 → Obj β => (![w 0, w 1, w 2, w 3], w 4)
  refine ⟨fun w => p (f w), hp.subst (f := f) ?_, ?_⟩
  · intro t ht
    cases ht with
    | last => exact .coord 4
    | prev hu =>
      obtain ⟨i, rfl⟩ := hu
      fin_cases i
      · exact .coord 0
      · exact .coord 1
      · exact .coord 2
      · exact .coord 3
  · intro a b c d
    exact he ![a, b, c, d]

theorem Bounded.rud_truth (h : Order.IsSuccLimit β) (hp : Bounded Mem v p) :
    ∃ (n : ℕ) (a : Γ → Fin n → Obj β) (e : RudExpr n),
      (∀ i, Term v (fun w => a w i)) ∧
      ∀ w, e.eval (fun i => (a w i).val) = OrdinalRecursion.truthFlag (p w) := by
  classical
  obtain ⟨s, hs, ht, hc⟩ := hp.truthFlag
  let _ := hs.fintype
  let m := Fintype.card s
  let j : s ≃ Fin m := Fintype.equivFin s
  let σ : (Γ → Obj β) → RudExpr (m + 1) := fun t =>
    if hu : t ∈ s then .var (j ⟨t, hu⟩).succ else .var 0
  let a : Γ → Fin (m + 1) → Obj β :=
    fun w => Fin.cons (ops h).empty fun i => (j.symm i).val w
  obtain ⟨e, he⟩ := hc σ
  refine ⟨m + 1, a, e, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact .param (ops h).empty
    | succ i => exact ht _ (j.symm i).property
  · intro w
    apply he w
    intro t hu
    simp [σ, hu, a, RudExpr.eval]

theorem Native4.rud_truth (h : Order.IsSuccLimit β) (n : Native4 Mem E) :
    ∃ (m : ℕ) (a : (Fin 5 → Obj β) → Fin m → Obj β) (e : RudExpr m),
      (∀ i, Term (coords 5) (fun w => a w i)) ∧
      ∀ P N U V, E P N U V ↔
        ∃ w, (∅ : ZFSet.{u}) ∈ e.eval (fun i => (a ![P, N, U, V, w] i).val) := by
  obtain ⟨p, hp, he⟩ := n.packed h
  obtain ⟨m, a, e, ht, hf⟩ := hp.rud_truth h
  refine ⟨m, a, e, ht, ?_⟩
  intro P N U V
  rw [he]
  apply exists_congr
  intro w
  rw [hf, mem_truthFlag]
  exact (and_iff_right rfl).symm

end

end OrdinalRecursion
