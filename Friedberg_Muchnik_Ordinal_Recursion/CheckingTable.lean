module

public import Friedberg_Muchnik_Ordinal_Recursion.CheckingCertificate

namespace OrdinalRecursion

@[expose] public section

open Order Ordinal

universe u

variable {β μ : Ordinal.{u}} {Γ : Type (u+1)} {v : Scope Γ (Obj β)}
  {E : Obj β → Obj β → Prop} {F : Obj β → Obj β → Obj β → Prop}

def TraceSign (positive : Bool) (p : Prop) : Prop := if positive then p else ¬ p

theorem Bounded.signed {p : Γ → Prop} (hp : Bounded Mem v p) (positive : Bool) :
    Bounded Mem v (fun w => TraceSign positive (p w)) := by
  cases positive
  · exact hp.neg
  · exact hp

namespace Approximates

def Hit (T x : Obj β) : Prop := ∃ i, Cut (c β) i ∧ Mem (Eval.pair x i) T

theorem hit_bounded (h : IsSuccLimit β) (l : CofBelow β) {T x : Γ → Obj β}
    (ht : Term v T) (hx : Term v x) : Bounded Mem v (fun w => Hit (T w) (x w)) :=
  (Term.param (point h (l.1.trans_le (projectum_le h)))).simple.bex
    ((Eval.simple_pair hx.lift.simple Term.last.simple).mem ht.lift.simple)

def Projection (positive : Bool) (D T Z : Obj β) : Prop :=
  ∀ x, Mem x Z ↔ Mem x D ∧ TraceSign positive (Hit T x)

theorem projection_bounded (h : IsSuccLimit β) (l : CofBelow β) (positive : Bool)
    {D T Z : Γ → Obj β} (hd : Term v D) (ht : Term v T) (hz : Term v Z) :
    Bounded Mem v (fun w => Projection positive (D w) (T w) (Z w)) := by
  have q := (hit_bounded h l ht.lift .last).signed positive
  have p := hz.simple.ball ((Bounded.mem .last hd.lift).conj q)
  have u := hd.simple.ball (q.implies (.mem .last hz.lift))
  apply (p.conj u).congr
  intro w
  exact ⟨fun ⟨a, b⟩ x => ⟨a x, fun ⟨d, t⟩ => b x d t⟩,
    fun t => ⟨fun x => (t x).mp, fun x d s => (t x).mpr ⟨d, s⟩⟩⟩

def Verify (positive : Bool) (F : Obj β → Obj β → Obj β → Prop) (a D Z : Obj β) : Prop :=
  ∃ T, Table F a D T ∧ Projection positive D T Z

theorem verify_strict (h : IsSuccLimit β) (l : CofBelow β) (e : Approximates E F)
    (positive : Bool) {a D Z : Γ → Obj β} (ha : Term v a) (hd : Term v D) (hz : Term v Z) :
    SigmaTwo Mem v (fun w => Verify positive F (a w) (D w) (Z w)) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have t := (SigmaTwo.rejection (e.table_rejection h l ha.lift hd.lift .last)).congr
    (fun _ => not_not)
  exact (t.conj (SigmaOne.matrix
    (projection_bounded h l positive hd.lift .last hz.lift)).strict).ex

theorem projection_iff (e : Approximates E F) {a D T : Obj β} (t : Table F a D T)
    (positive : Bool) (Z : Obj β) :
    Projection positive D T Z ↔ ∀ x, Mem x Z ↔ Mem x D ∧ TraceSign positive (E a x) := by
  apply forall_congr'
  intro x
  apply iff_congr Iff.rfl
  apply and_congr_right
  intro hx
  rw [Hit, e.covered_iff t hx]

theorem verify_exact (h : IsSuccLimit β) (l : CofBelow β) (e : Approximates E F)
    (positive : Bool) (hm : μ < projectum β) {D H : Obj β}
    (inj : InjectionTable D (point h (hm.trans_le (projectum_le h))) H)
    (a : Obj β) :
    (∃! Z, Verify positive F a D Z) ∧
      ∀ Z, Verify positive F a D Z ↔ ∀ x, Mem x Z ↔ Mem x D ∧ TraceSign positive (E a x) := by
  obtain ⟨T, t⟩ := e.table_exists h l hm inj a
  have eq (Z : Obj β) : Verify positive F a D Z ↔
      ∀ x, Mem x Z ↔ Mem x D ∧ TraceSign positive (E a x) := by
    refine ⟨fun ⟨_, t', u⟩ => (e.projection_iff t' positive Z).mp u, ?_⟩
    exact fun p => ⟨T, t, (e.projection_iff t positive Z).mpr p⟩
  obtain ⟨Z, hz⟩ := ((hit_bounded h l (.param T) (.coord 0)).signed positive).separate
    (p := fun x => TraceSign positive (Hit T x)) D
  have p : Verify positive F a D Z := ⟨T, t, hz⟩
  refine ⟨⟨Z, p, ?_⟩, eq⟩
  exact fun Y q => obj_ext (fun x => ((eq Y).mp q x).trans ((eq Z).mp p x).symm)

end Approximates

theorem Native2.strict_trace_test (h : IsSuccLimit β) (l : CofBelow β) (n : Native2 Mem E)
    (positive : Bool) :
    ∃ V : Obj β → Obj β → Obj β → Prop,
      (∀ {Γ : Type (u+1)} {v : Scope Γ (Obj β)} {a D Z : Γ → Obj β},
        Term v a → Term v D → Term v Z → SigmaTwo Mem v (fun w => V (a w) (D w) (Z w))) ∧
      ∀ {μ} (hm : μ < projectum β) {D H : Obj β},
        InjectionTable D (point h (hm.trans_le (projectum_le h))) H → ∀ a,
          (∃! Z, V a D Z) ∧
          ∀ Z, V a D Z ↔ ∀ x, Mem x Z ↔ Mem x D ∧ TraceSign positive (E a x) := by
  obtain ⟨F, e⟩ := native_stages h n
  exact ⟨_, fun ha hd hz => e.verify_strict h l positive ha hd hz,
    fun {_} hm {_ _} inj a => e.verify_exact h l positive hm inj a⟩

end
end OrdinalRecursion
