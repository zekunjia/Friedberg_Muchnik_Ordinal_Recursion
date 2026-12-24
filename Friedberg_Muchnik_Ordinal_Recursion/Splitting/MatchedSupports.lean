module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.MatchedColors

@[expose] public section

namespace OrdinalRecursion.Splitting.Matched

open Ordinal Order Eval High NativeRun Greedy Tame

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  {X : Obj β → Prop} {E F G : Obj β → Obj β → Prop} {j : Obj β → Obj β}

def CheckAt (F G : Obj β → Obj β → Prop) (i : Bool) (P t : Obj β) :=
  ∃ L J M, Fresh F t L ∧ G t J ∧ Chosen h l F G t M ∧
    ∀ z, Mem z L → Mem (snd z) P → Paint h i J M z

theorem Data.check_native (d : Data X j E F G) (i : Bool) :
    Native2 Mem (CheckAt h l F G i) := by
  let v := coords (α := Obj β) 2
  have t (k : Fin 2) := (@Term.coord (Obj β) 2 k).lift.lift.lift
  have L := (Term.last (v := v)).lift.lift
  have J := (Term.last (v := Bind v)).lift
  have M := Term.last (v := Bind (Bind v))
  have z := Term.last (v := Bind (Bind (Bind v)))
  have b := L.simple.ball (((simple_snd z.simple).mem (t 0).lift.simple).implies
    (bounded_paint h i J.lift M.lift z))
  exact (((d.input.fresh_native h).apply (t 1) L).conj ((d.requests.native.apply (t 1) J).conj
    (((d.chosen_native h l).apply (t 1) M).conj (.matrix b)))).ex.ex.ex

theorem Data.strict (d : Data X j E F G) (i : Bool) {Thin : Obj β → Prop}
    (test : StrictPredicate Mem (fun T => Thin T ∧ positive (Part h l F G i) T))
    (size : ∀ T k, positive X T → Cut (projectum β) k →
      (∀ x, Mem x T → ∃ r, Mem r k ∧ Win h l F G r (j x)) → Thin T) :
    StrictPredicate Mem (positive (Part h l F G i)) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let v := coords (α := Obj β) 1
  have P := (@Term.coord (Obj β) 1 0).lift.lift.lift
  have s := (Term.last (v := v)).lift.lift
  have A := (Term.last (v := Bind v)).lift
  have T := Term.last (v := Bind (Bind v))
  have n := d.check_native h l i
  have earlierTests := ((n.apply P.lift .last).forall_below_sigmaOneCof h s)
  have all := (n.apply P s).conj earlierTests
  have a := (d.input.native.apply s A).conj ((SigmaOne.matrix (bounded_tail P A T)).conj all)
  have p := d.partition h l
  have b := test.apply T
  apply (a.strict.conj b).ex.ex.ex.congr
  intro w
  constructor
  · rintro ⟨s, A, T, ⟨u, t, current, hs, past⟩, _, y⟩ x m
    by_cases c : Mem x T
    · exact y x c
    obtain ⟨z, mz, rfl⟩ := Classical.byContradiction fun no => c ((t x).mpr ⟨m, no⟩)
    obtain ⟨r, L, f, q⟩ := d.input.first h ((d.input.cover z).mpr ⟨s, A, u, mz⟩)
    obtain ⟨⟨B, e, _⟩, first⟩ := (d.input.fresh_iff f).mp q
    have hr := d.input.domain _ _ e
    have good : CheckAt h l F G i (w 0) r := by
      rcases compare hr hs with before | rfl | after
      · exact past r before
      · exact current
      · exact (first ⟨s, A, after, u, mz⟩).elim
    obtain ⟨K, J, M, a, g, v, ok⟩ := good
    obtain rfl := (d.input.fresh_total h r hr).unique f a
    exact ⟨r, L, J, M, z, f, g, v, q, rfl, ok z q m⟩
  · intro q
    obtain ⟨s, A, T, k, f, t, c, r⟩ := d.tail h l q
    have hs := d.input.domain _ _ f
    have good (u) (hu : Cut (sigmaOneCof β) u) : CheckAt h l F G i (w 0) u := by
      obtain ⟨L, a, _⟩ := d.input.fresh_total h _ hu
      obtain ⟨J, g, _⟩ := d.requests.total _ hu
      obtain ⟨M, v, _⟩ := d.chosen_total h l _ hu
      exact ⟨L, J, M, a, g, v, fun z m x => d.agree h l a g v m (q _ x)⟩
    have y : positive (Part h l F G i) T := fun x m => q x ((t x).mp m).1
    refine ⟨s, A, T, ⟨f, t, good s hs, hs, fun u m => good u (earlier m hs)⟩, ?_, y⟩
    exact size T k (fun x m => p.subset i (y x m)) c r

end OrdinalRecursion.Splitting.Matched
