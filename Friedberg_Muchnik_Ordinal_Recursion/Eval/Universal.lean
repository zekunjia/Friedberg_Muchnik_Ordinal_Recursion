module

public import Friedberg_Muchnik_Ordinal_Recursion.Definability.Witness
public import Friedberg_Muchnik_Ordinal_Recursion.Eval.Semantics
public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.BasisComplete

@[expose] public section

namespace OrdinalRecursion

universe u
open Ordinal Order

variable {β : Ordinal.{u}} (h : IsSuccLimit β)

namespace Eval

def Compiled (f : Input β → ZFSet.{u}) : Prop :=
  ∃ e : Obj β, ∀ w, ∃ y : Obj β, y.val = f w ∧ ∀ z, Evaluates h w e z ↔ y = z

theorem compiled_term {t : Input β → Obj β} (ht : Term (coords 5) t) :
    Compiled h (fun w => (t w).val) := by
  cases ht with
  | var i =>
    obtain ⟨i, rfl⟩ := i
    exact ⟨var h i, fun w => ⟨w i, rfl, evaluates_var h w i⟩⟩
  | param x => exact ⟨literal h x, fun w => ⟨x, rfl, evaluates_literal h w x⟩⟩

theorem compiled_binary (j : Fin 7) (f g : Input β → ZFSet.{u})
    (p : Compiled h f) (q : Compiled h g) :
    Compiled h (fun w => (FamilyBasis.basisExpr j).eval ![f w, g w]) := by
  obtain ⟨a, ha⟩ := p
  obtain ⟨b, hb⟩ := q
  refine ⟨node h j a b, fun w => ?_⟩
  obtain ⟨s, hs, ps⟩ := ha w
  obtain ⟨t, ht, pt⟩ := hb w
  refine ⟨op j s t, ?_, ?_⟩
  · have eq : (fun i => (![s, t] i).val) = ![f w, g w] := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hs
      · refine Fin.cases ?_ (fun i => Fin.elim0 i) i
        exact ht
    exact congrArg (FamilyBasis.basisExpr j).eval eq
  · intro y
    rw [evaluates_node]
    constructor
    · rintro ⟨s', t', val₁, val₂, eq⟩
      rw [(ps s').1 val₁, (pt t').1 val₂]
      exact eq
    · intro eq
      exact ⟨s, t, (ps s).2 rfl, (pt t).2 rfl, eq⟩

theorem compiled_rud {m : ℕ} (a : Input β → Fin m → Obj β)
    (ht : ∀ i, Term (coords 5) (fun w => a w i)) (e : RudExpr m) :
    Compiled h (fun w => e.eval (fun i => (a w i).val)) :=
  FamilyBasis.complete (A := Compiled h) (compiled_binary h) e
    (a := fun w i => (a w i).val) (fun i => compiled_term h (ht i))

end Eval

def universalTable (h : IsSuccLimit β) : ObjRel5 β :=
  fun e P N U V => ∃ w y, Eval.Evaluates h ![P, N, U, V, w] e y ∧ Mem (ops h).empty y

theorem universalTable_native : Native5 Mem (universalTable h) := by
  have t := @Term.coord (Obj β) 5
  have w := Term.last (v := coords (α := Obj β) 5)
  have y := Term.last (v := Bind (coords (α := Obj β) 5))
  let f := fun u : ((Fin 5 → Obj β) × Obj β) × Obj β =>
    ![u.1.1 1, u.1.1 2, u.1.1 3, u.1.1 4, u.1.2]
  have app : ∀ i, Term (Bind (Bind (coords 5))) (fun u => f u i) := by
    intro i
    refine Fin.cases (t 1).lift.lift (fun i => ?_) i
    refine Fin.cases (t 2).lift.lift (fun i => ?_) i
    refine Fin.cases (t 3).lift.lift (fun i => ?_) i
    refine Fin.cases (t 4).lift.lift (fun i => ?_) i
    exact Fin.cases w.lift (fun i => Fin.elim0 i) i
  have eval := Eval.evaluates_native h (input := f) app (t 0).lift.lift y
  exact (eval.conj (.matrix (.mem (.param (ops h).empty) y))).ex.ex

theorem universalTable_enumerates : Enumerates Mem (universalTable h) := by
  intro E n
  obtain ⟨m, a, e, ht, spec⟩ := n.rud_truth h
  obtain ⟨k, code⟩ := Eval.compiled_rud h a ht e
  refine ⟨k, fun P N U V => ?_⟩
  rw [spec]
  apply exists_congr
  intro w
  obtain ⟨y, eq, val⟩ := code ![P, N, U, V, w]
  change y.val = e.eval (fun i => (a ![P, N, U, V, w] i).val) at eq
  rw [← eq]
  constructor
  · exact fun yes => ⟨y, (val y).2 rfl, yes⟩
  · rintro ⟨z, accept, yes⟩
    rw [(val z).1 accept]
    exact yes

theorem universalTable_spec : Universal Mem (universalTable h) :=
  ⟨universalTable_native h, universalTable_enumerates h⟩

theorem universalTable_sections (e : Obj β) : Native4 Mem (universalTable h e) :=
  (universalTable_native h).apply (.param e) (.coord 0) (.coord 1) (.coord 2) (.coord 3)

end OrdinalRecursion
