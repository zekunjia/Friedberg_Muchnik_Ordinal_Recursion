module

public import Friedberg_Muchnik_Ordinal_Recursion.Eval.Certificates

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order ZFSet

universe u

variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {p : Γ → Obj β} {A B : Obj β → Prop}

def tagCode : RudExpr 2 :=
  .bUnion (.var 1) (.sing (.orderedPair (.var 1) (.var 0)))

noncomputable def tagSupport (k P : Obj β) : Obj β := tagCode.evalObj ![k, P]

theorem simple_tagSupport (k : Obj β) (hp : Simple v p) :
    Simple v (fun w => tagSupport k (p w)) :=
  Eval.simple_binary tagCode (Term.param k).simple hp

theorem mem_tagSupport {k P z : Obj β} :
    Mem z (tagSupport k P) ↔ ∃ x, Mem x P ∧ z = Eval.pair k x := by
  unfold Mem tagSupport
  simp only [tagCode, RudExpr.evalObj, RudExpr.mem_eval_bUnion, RudExpr.eval_sing,
    RudExpr.eval_orderedPair, mem_singleton]
  change (∃ x, x ∈ P.val ∧ z.val = ZFSet.pair k.val x) ↔ _
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨objOfMem (y := P) hx, hx, Subtype.ext e⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, hx, rfl⟩

theorem tagSupport_iff (k : Obj β) (e : ∀ x, A x ↔ B (Eval.pair k x)) (P N : Obj β) :
    H Mem A P N ↔ H Mem B (tagSupport k P) (tagSupport k N) := by
  constructor
  · rintro ⟨p, n⟩
    constructor
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_tagSupport.mp hz
      exact (e x).mp (p x hx)
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_tagSupport.mp hz
      exact fun b => n x hx ((e x).mpr b)
  · rintro ⟨p, n⟩
    exact ⟨fun x hx => (e x).mpr (p _ (mem_tagSupport.mpr ⟨x, hx, rfl⟩)),
      fun x hx a => n _ (mem_tagSupport.mpr ⟨x, hx, rfl⟩) ((e x).mp a)⟩

theorem strong_of_tag (_h : IsSuccLimit β) (k : Obj β) (e : ∀ x, A x ↔ B (Eval.pair k x)) :
    Strong Mem A B := by
  refine ⟨fun P N U V => U = tagSupport k P ∧ V = tagSupport k N, ?_, ?_⟩
  · have t := @Term.coord (Obj β) 4
    exact .matrix (((t 2).simple.eq (simple_tagSupport k (t 0).simple)).conj
      ((t 3).simple.eq (simple_tagSupport k (t 1).simple)))
  · intro P N
    rw [tagSupport_iff k e]
    constructor
    · exact fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩
      exact h

end OrdinalRecursion.Splitting
