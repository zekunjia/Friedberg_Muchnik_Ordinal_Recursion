module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Rectangle
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Syntax
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet High Pairing

universe u

variable {β δ : Ordinal.{u}} {h : IsSuccLimit β} {D E S : Obj β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {X Y Z : Γ → Obj β}

theorem simple_cut (h : IsSuccLimit β) (d : δ ≤ β) (x : Simple v X) :
    Bounded Mem v (fun w => Cut δ (X w)) := by
  refine (Bounded.cut h d (@Term.coord (Obj β) 1 0)).subst_simple (f := fun w => ![X w]) ?_
  rintro _ ⟨i, rfl⟩
  exact Fin.cases x (fun k => Fin.elim0 k) i

theorem pair_prod {x y : Obj β} : Mem (Eval.pair x y) (productObj D E) ↔ Mem x D ∧ Mem y E :=
  pair_mem_prod

def SmallDomain (h : IsSuccLimit β) (D : Obj β) : Prop :=
  ∃ δ, ∃ d : δ < projectum β, ∃ H, InjectionTable D (point h (d.trans_le (projectum_le h))) H

theorem small_ordinal (h : IsSuccLimit β) (c : Cut (projectum β) D) : SmallDomain h D := by
  obtain ⟨δ, d, rfl⟩ := (cut_iff h (projectum_le h) D).mp c
  have t := d.trans_le (projectum_le h)
  exact ⟨δ, d, (InternalTarget.refl h t).table h t t⟩

theorem inject_product {A B F H : Obj β} (a : InjectionTable D A F) (b : InjectionTable E B H) :
    ∃ J, InjectionTable (productObj D E) (productObj A B) J := by
  let R := fun x y => Mem x (productObj D E) ∧ Mem y (productObj A B) ∧
    RowAt F (fst x) (fst y) ∧ RowAt H (snd x) (snd y)
  have n : Bounded Mem (coords 2) (fun w => R (w 0) (w 1)) := by
    have x := (@Term.coord (Obj β) 2 0).simple
    have y := (@Term.coord (Obj β) 2 1).simple
    exact (x.mem (Term.param _).simple).conj ((y.mem (Term.param _).simple).conj
      ((Short.simple_row (Term.param _).simple (simple_fst x) (simple_fst y)).conj
        (Short.simple_row (Term.param _).simple (simple_snd x) (simple_snd y))))
  obtain ⟨J, _, e⟩ := internal_relation (E := R) (X := productObj D E) (Y := productObj A B)
    n (fun _ _ q => ⟨q.1, q.2.1⟩)
  refine ⟨J, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, v, rfl, m, k⟩ := productObj_iff.mp hx
    obtain ⟨y, hy, r⟩ := a.1 u m
    obtain ⟨z, hz, t⟩ := b.1 v k
    have p : Mem (Eval.pair y z) (productObj A B) := pair_prod.mpr ⟨hy, hz⟩
    exact ⟨_, p, (e _ _).mpr ⟨hx, p, by simp only [fst_pair, snd_pair];exact ⟨r, t⟩⟩⟩
  · intro x hx y hy u hu v hv m k
    obtain ⟨x₁, x₂, rfl, h₁, h₂⟩ := productObj_iff.mp hx
    obtain ⟨y₁, y₂, rfl, p₁, p₂⟩ := productObj_iff.mp hy
    obtain ⟨u₁, u₂, rfl, g₁, g₂⟩ := productObj_iff.mp hu
    obtain ⟨v₁, v₂, rfl, q₁, q₂⟩ := productObj_iff.mp hv
    have r := ((e _ _).mp m).2.2
    have s := ((e _ _).mp k).2.2
    simp only [fst_pair, snd_pair] at r s
    rw [Eval.pair_eq, Eval.pair_eq]
    exact and_congr (a.2 _ h₁ _ p₁ _ g₁ _ q₁ r.1 s.1) (b.2 _ h₂ _ p₂ _ g₂ _ q₂ r.2 s.2)

theorem SmallDomain.prod (a : SmallDomain h D) (b : SmallDomain h E) :
    SmallDomain h (productObj D E) := by
  obtain ⟨δ, d, F, p⟩ := a
  obtain ⟨η, m, H, q⟩ := b
  obtain ⟨_, r⟩ := inject_product p q
  obtain ⟨_, t⟩ := rectangle_table h d m
  exact ⟨_, code_lt_projectum h d m, r.compose t⟩

noncomputable def Box : ℕ → Obj β → Obj β
  | 0, s => s
  | n + 1, s => productObj s (Box n s)

theorem simple_box (n : ℕ) (x : Simple v X) : Simple v (fun w => Box n (X w)) := by
  induction n with
  | zero => exact x
  | succ n ih => exact simple_product x ih

theorem box_small (h : IsSuccLimit β) (n : ℕ) (c : Cut (projectum β) S) :
    SmallDomain h (Box n S) := by
  induction n with
  | zero => exact small_ordinal h c
  | succ n ih => exact (small_ordinal h c).prod ih

def Tabulate (n : ℕ) (sign : Bool) (P : Obj β → Obj β → Prop) (a S T : Obj β) : Prop :=
  Cut (projectum β) S ∧ ∀ z, Mem z T ↔ Mem z (Box n S) ∧ SignedProp sign (P a z)

variable {P : Obj β → Obj β → Prop}

theorem tabulate_total (h : IsSuccLimit β) (l : CofBelow β) (n : ℕ) (sign : Bool)
    (p : Native2 Mem P) (a : Obj β) (c : Cut (projectum β) S) :
    ∃! T, Tabulate n sign P a S T := by
  obtain ⟨V, _, q⟩ := p.strict_trace_test h l sign
  obtain ⟨δ, d, F, r⟩ := box_small h n c
  obtain ⟨⟨T, t, u⟩, e⟩ := q d r a
  exact ⟨T, ⟨c, (e T).mp t⟩, fun _ m => u _ ((e _).mpr m.2)⟩

theorem tabulate_strict (h : IsSuccLimit β) (l : CofBelow β) (n : ℕ) (sign : Bool)
    (p : Native2 Mem P) (a : Simple v X) (s : Simple v Y) (t : Simple v Z) :
    SigmaTwo Mem v (fun w => Tabulate n sign P (X w) (Y w) (Z w)) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  obtain ⟨V, m, q⟩ := p.strict_trace_test h l sign
  have k := @Term.coord (Obj β) 3
  have test : SigmaTwo Mem v (fun w => V (X w) (Box n (Y w)) (Z w)) := by
    refine (m (k 0) (k 1) (k 2)).subst_simple
      (f := fun w => ![X w, Box n (Y w), Z w]) ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact a
    · exact simple_box n s
    · exact t
  refine ((SigmaOne.strict (.matrix (simple_cut h (projectum_le h) s))).conj test).congr ?_
  intro w
  apply and_congr_right
  intro c
  obtain ⟨δ, d, F, r⟩ := box_small h n c
  exact (q d r (X w)).2 _

end
end OrdinalRecursion.Long
