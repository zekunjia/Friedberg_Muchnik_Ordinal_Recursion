module

public import Friedberg_Muchnik_Ordinal_Recursion.RegularEqualPlacement
public import Friedberg_Muchnik_Ordinal_Recursion.HighCollection
public import Friedberg_Muchnik_Ordinal_Recursion.JensenChoice
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.EqualCase

@[expose] public section

open Ordinal Order ZFSet High NativeRun

universe u
variable {β : Ordinal.{u}} {E : Obj β → Obj β → Prop}
  {i j x y H r s : Obj β} {A : Rule β}

def Request (E : Obj β → Obj β → Prop) (i H r : Obj β) : Prop :=
  ∃ X, E i X ∧ Mem i (start r) ∧ Mem (start r) (middle r) ∧ Mem (middle r) (snd r) ∧
    Cut (projectum β) (snd r) ∧ (∀ u, Mem u H → Mem (snd (snd u)) (start r)) ∧
    (Unbounded X → Mem (start r) X ∧ Mem (middle r) X)

theorem request_native (h : IsSuccLimit β) (lt : projectum β < β) (e : Presentation E) :
    Native3 Mem (Request E) := by
  let p := point h lt
  have g := @Term.coord (Obj β) 3
  have i := (g 0).lift
  have r := (g 2).lift
  have X := Term.last (v := coords (α := Obj β) 3)
  have a := simple_start r.simple
  have b := simple_middle r.simple
  have z := simple_snd r.simple
  have k := Term.last (v := Bind (coords (α := Obj β) 3))
  have ub := Bounded.ball (.param p)
    ((Term.param p).simple.bex ((Bounded.mem k.lift .last).conj (Bounded.mem .last X.lift.lift)))
  have prev := Bounded.ball (g 1).lift ((simple_snd (simple_snd k.simple)).mem
    (simple_start r.lift.simple))
  exact ((e.native.apply i X).conj (.matrix ((i.simple.mem a).conj ((a.mem b).conj
    ((b.mem z).conj ((z.mem (Term.param p).simple).conj
      (prev.conj (ub.implies ((a.mem X.simple).conj (b.mem X.simple)))))))))).ex

theorem choose_rule (h : IsSuccLimit β) (lt : projectum β < β) (e : Presentation E) :
    ∃ A : Rule β, Native4 Mem A ∧ NativeRun.Single A ∧
      (∀ z i H r, A z i H r → Request E i H r) ∧
      ∀ z i H, (∃ r, Request E i H r) → ∃ r, A z i H r := by
  have t := @Term.coord (Obj β) 3
  obtain ⟨F, n, sub, one, dom⟩ := SigmaOne.uniformize h
    (R := fun w : Fin 3 → Obj β => Request E (w 1) (w 2))
    ((request_native h lt e).apply (t 1).lift (t 2).lift .last)
  refine ⟨fun z i H r => F ![z, i, H] r, ?_, fun z i H _ => one ![z, i, H],
    fun z i H => sub ![z, i, H], fun z i H => dom ![z, i, H]⟩
  refine n.subst (f := fun w : Fin 4 → Obj β => (![w 0, w 1, w 2], w 3)) ?_
  intro _ ht
  cases ht with
  | last => exact .coord 3
  | prev hg =>
    obtain ⟨j, rfl⟩ := hg
    fin_cases j
    · exact .coord 0
    · exact .coord 1
    · exact .coord 2

theorem above (h : IsSuccLimit β) (ci : Cut (projectum β) i) :
    ∃ a, Cut (projectum β) a ∧ Mem i a := by
  obtain ⟨k, hk, rfl⟩ := (cut_iff h (projectum_le h) i).mp ci
  have s := (projectum_limit h).succ_lt hk
  exact ⟨point h (s.trans_le (projectum_le h)), (cut_point h _).mpr s,
    (point_mem h _ _).mpr (lt_succ k)⟩

theorem beyond (h : IsSuccLimit β) (eq : c β = projectum β) {z : Obj β}
    (one : NativeRun.Single A) (sub : ∀ z i H r, A z i H r → Request E i H r) (v : Valid A z i H) :
    ∃ t, Cut (projectum β) t ∧ Mem i t ∧ ∀ u, Mem u H → Mem (snd (snd u)) t := by
  let R := fun x y => ∃ r, RowAt H x r ∧ snd r = y
  have n : Native2 Mem R := by
    have a := @Term.coord (Obj β) 2
    have r := Term.last (v := coords (α := Obj β) 2)
    exact (SigmaOne.matrix ((Bounded.rowAt (.param H) (a 0).lift r).conj
      ((simple_snd r.simple).eq (a 1).lift.simple))).ex
  have ci : Cut (projectum β) i := eq ▸ v.2.1
  obtain ⟨k, hk, ik⟩ := (cut_iff h (projectum_le h) i).mp ci
  obtain ⟨b, hb, bound⟩ := high_partial_bound h eq.ge hk n (by
    rintro x _ _ _ _ _ ⟨r, m, rfl⟩ ⟨s, w, rfl⟩
    rw [v.1.unique m w])
  have lt := max_lt ((projectum_limit h).succ_lt hk) (hb.trans_eq eq)
  refine ⟨point h (lt.trans_le (projectum_le h)), (cut_point h _).mpr lt, ?_, ?_⟩
  · rw [ik, point_mem]
    exact (lt_succ _).trans_le (le_max_left _ _)
  · intro u mu
    obtain ⟨x, m, r, w, rfl⟩ := (v.exact one u).mp mu
    obtain ⟨_, _, _, _, _, c, _, _⟩ := sub _ _ _ _ w.choose_spec.2
    have mx : Cut k x := by rw [ik] at m; exact m
    have row : RowAt H x r := by rw [RowAt, Scale.orderedObj_eval]; exact mu
    rw [snd_pair]
    exact toZFSet_subset_toZFSet_iff.mpr (le_max_right _ _)
      (bound x (snd r) mx (eq.symm ▸ c) ⟨r, row, rfl⟩)

theorem request_exists (h : IsSuccLimit β) (eq : c β = projectum β) (e : Presentation E)
    (one : NativeRun.Single A) (sub : ∀ z i H r, A z i H r → Request E i H r)
    {z : Obj β} (v : Valid A z i H) : ∃ r, Request E i H r := by
  obtain ⟨t, ct, it, prev⟩ := beyond h eq one sub v
  obtain ⟨X, eX, _⟩ := e.total i (eq ▸ v.2.1)
  obtain ⟨a, b, ca, ta, cb, ab, hit⟩ : ∃ a b, Cut (projectum β) a ∧ Mem t a ∧
      Cut (projectum β) b ∧ Mem a b ∧ (Unbounded X → Mem a X ∧ Mem b X) := by
    by_cases big : Unbounded X
    · obtain ⟨a, ca, ta, ma⟩ := big t ct
      obtain ⟨b, cb, ab, mb⟩ := big a ca
      exact ⟨a, b, ca, ta, cb, ab, fun _ => ⟨ma, mb⟩⟩
    · obtain ⟨a, ca, ta⟩ := above h ct
      obtain ⟨b, cb, ab⟩ := above h ca
      exact ⟨a, b, ca, ta, cb, ab, fun u => (big u).elim⟩
  obtain ⟨q, cq, bq⟩ := above h cb
  refine ⟨record a b q, X, eX, ?_⟩
  simp only [start_record, middle_record, snd_record]
  exact ⟨trans ca it ta, ab, bq, cq, fun u m => trans ca (prev u m) ta, hit⟩

end

end OrdinalRecursion.EqualCase
