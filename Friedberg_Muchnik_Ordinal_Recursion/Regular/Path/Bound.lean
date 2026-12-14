module

public import Friedberg_Muchnik_Ordinal_Recursion.Regular.PartialBounds
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Path.Walk
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Regular.Path

@[expose] public section
open Ordinal Order High Pairing
open Eval (pair simple_pair)
universe u
variable {β δ : Ordinal.{u}} {B a x y z n : Obj β}

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {p q D A X N : Γ → Obj β}

theorem bounded_link (B : Obj β) (s : Simple v q) (t : Simple v p) :
    Bounded Mem v (fun w => Link B (q w) (p w)) := by
  refine .conj ?_ ((simple_pair (simple_snd s) (simple_snd t)).mem (Term.param B).simple)
  have c := Bounded.successor (@Term.coord (Obj β) 2 0) (.coord 1)
  refine c.subst_simple (f := fun w => ![fst (q w), fst (p w)]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact simple_fst s
  · exact simple_fst t

theorem bounded_valid (z B : Obj β) (k : Term v A) (d : Term v D) :
    Bounded Mem v (fun w => Valid z B (A w) (D w)) := by
  have r := (Term.last (v := v)).simple
  exact .ball d ((((simple_fst r).eq (Term.param z).simple).conj
    ((simple_snd r).eq k.lift.simple)).disj
      (d.lift.simple.bex (bounded_link B Term.last.simple r.lift)))

theorem native_walk (z B : Obj β) (k : Term v A) (i : Term v N) (x : Term v X) :
    SigmaOne Mem v (fun w => Reaches z B (A w) (N w) (X w)) := by
  have r := (Term.last (v := Bind v)).simple
  have t := ((simple_fst r).eq i.lift.lift.simple).conj ((simple_snd r).eq x.lift.lift.simple)
  exact (SigmaOne.matrix ((bounded_valid z B k.lift .last).conj
    ((Term.last (v := v)).simple.bex t))).ex

end

def Entry (h : IsSuccLimit β) (δ : Ordinal.{u}) (B k x : Obj β) : Prop :=
  ∃ a n, Reads (code δ ω) k a n ∧ Cut δ a ∧ Cut ω n ∧ Reaches (zeroObj h) B a n x

theorem native_entry (h : IsSuccLimit β) (hd : δ < projectum β)
    (hw : ω < projectum β) (B : Obj β) : Native2 Mem (Entry h δ B) := by
  have g := projectum_le h
  have a := (Term.last (v := coords (α := Obj β) 2)).lift
  have t := @Term.coord (Obj β) 2
  have r := bounded_reads h ((code_lt_projectum h hd hw).trans_le g) (t 0).lift.lift a .last
  have d := Bounded.cut h (hd.le.trans g) a
  have s := Bounded.cut h (hw.le.trans g) (Term.last (v := Bind (coords 2)))
  exact ((SigmaOne.matrix r).conj ((SigmaOne.matrix d).conj ((SigmaOne.matrix s).conj
    (native_walk (zeroObj h) B a .last (t 1).lift.lift)))).ex.ex

theorem bound (h : IsSuccLimit β) (hd : projectumCof β = projectum β)
    (hw : ω < projectum β) (lt : δ < projectum β)
    (single : ∀ k x y : Obj β, Mem (pair k x) B → Mem (pair k y) B → x = y) :
    ∃ u < projectum β, ∀ a x (n : ℕ), Cut δ a → Cut (projectum β) x →
      Reaches (zeroObj h) B a (num h n) x → Cut u x := by
  obtain ⟨u, hu, r⟩ := regular_partial_bound h hd (code_lt_projectum h lt hw)
    (native_entry h lt hw B) (by
      rintro k x y _ _ _ ⟨a, i, ⟨j, _, e, f, g⟩, _, w, p⟩ ⟨a', i', ⟨j', _, e', f', g'⟩, _, _, q⟩
      obtain rfl := toZFSet_injective (e.trans e'.symm)
      obtain rfl := (Subtype.ext (f.symm.trans f') : a = a')
      obtain rfl := (Subtype.ext (g.symm.trans g') : i = i')
      obtain ⟨ν, hν, b⟩ := mem_toZFSet_iff.mp w
      obtain ⟨n, rfl⟩ := lt_omega0.mp hν
      have iEq : i = num h n := Subtype.ext b.symm
      rw [iEq] at p q
      exact unique h single p q)
  refine ⟨u, hu, ?_⟩
  intro a x n ha hx g
  obtain ⟨i, hi, e⟩ := mem_toZFSet_iff.mp ha
  have l := code_lt_rectangle hi (natCast_lt_omega0 n)
  have c := code_lt_projectum h lt hw
  let k := point h ((l.trans c).trans_le (projectum_le h))
  refine r k x ((cut_point h _).mpr l) hx
    ⟨a, num h n, ⟨_, l, rfl, ?_, ?_⟩, ha, (cut_point h _).mpr (natCast_lt_omega0 n), g⟩
  · rw [unpair_code]
    exact e
  · rw [unpair_code]
    rfl

end
end OrdinalRecursion.Regular.Path
