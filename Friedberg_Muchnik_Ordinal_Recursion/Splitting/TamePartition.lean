module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TameSelection
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Partition
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Positive

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Eval High NativeRun

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β)
  {X : Obj β → Prop} {E F G : Obj β → Obj β → Prop}

namespace Tame

def Color (i : Bool) (q : Obj β) := SignedProp i (snd (snd q) = oneObj h)

theorem color_bounded {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {q : Γ → Obj β}
    (i : Bool) (a : Term v q) : Bounded Mem v (fun w => Color h i (q w)) := by
  have e := (simple_snd (simple_snd a.simple)).eq (Term.param (oneObj h)).simple
  cases i
  · exact e.neg
  · exact e

def Piece (F G : Obj β → Obj β → Prop) (i : Bool) (x : Obj β) :=
  ∃ s L q, Fresh F s L ∧ Mem x L ∧ Output h F G s q ∧ Color h i q

theorem Schedule.partition (d : Schedule X E F G) : Partition X (Piece h F G) := by
  have sub (i x) (p : Piece h F G i x) : X x := by
    obtain ⟨s, _, _, f, m, _⟩ := p
    exact (d.input.cover x).mpr ⟨s, ((d.input.fresh_iff f).mp m).1⟩
  constructor
  · intro i
    let v := coords (α := Obj β) 1
    have s := (Term.last (v := v)).lift.lift
    have L := (Term.last (v := Bind v)).lift
    have x := (@Term.coord (Obj β) 1 0).lift.lift.lift
    have step := ((d.output_native h).apply s .last).conj (.matrix (color_bounded h i .last))
    exact (((d.input.fresh_native h).apply s L).conj
      ((SigmaOne.matrix (.mem x L)).conj step)).ex.ex.ex
  · intro x
    constructor
    · intro m
      obtain ⟨s, L, f, n⟩ := d.input.first h m
      obtain ⟨q, v, _⟩ := d.output_total h _ f.choose_spec.choose_spec.2.1.1.1
      by_cases a : snd (snd q) = oneObj h
      · exact .inr ⟨s, L, q, f, n, v, a⟩
      · exact .inl ⟨s, L, q, f, n, v, a⟩
    · exact fun p => p.elim (sub false x) (sub true x)
  · rintro x ⟨s, L, q, a, m, u, no⟩ ⟨t, M, r, f, n, v, yes⟩
    obtain rfl := d.input.unique_time a f m n
    obtain rfl := Value.unique (d.step_single h) u v
    exact no yes

theorem Schedule.bounded (d : Schedule X E F G) (pc : projectum β ≤ sigmaOneCof β)
    {i : Bool} {P : Obj β} (p : positive (Piece h F G i) P) : ∃ s A, F s A ∧ Included P A := by
  obtain ⟨j, code⟩ := d.codes.onto (pair P (boolObj h (!i)))
  let q := pair j (pair P (boolObj h (!i)))
  have side : Color h (!i) q := by
    unfold Color q
    rw [snd_pair, snd_pair]
    cases i
    · exact rfl
    · exact zero_ne_one h
  have target : fst (snd q) = P := by unfold q; rw [snd_pair, fst_pair]
  have unused (t) : ¬ Output h F G t q := by
    intro out
    have witness := out
    obtain ⟨H, _, L, J, f, _, sel⟩ := witness
    rcases sel with ⟨_, ⟨_, x, m, a⟩, _⟩ | ⟨e, _⟩
    · rw [target] at a
      exact (d.partition h).excludes i (p x a) ⟨t, L, q, f, m, out, side⟩
    · have m : Mem (⟨{j.val}, singleton_mem_S j.property⟩ : Obj β) q :=
        ZFSet.mem_pair.mpr (.inl rfl)
      exact (ops h).empty_spec _ (e ▸ m)
  obtain ⟨a, J, u, m⟩ := (d.requests.cover q).mp ⟨j, _, rfl, code⟩
  obtain ⟨μ, lt, e⟩ := (cut_iff h (projectum_le h) j).mp (d.codes.domain _ _ code)
  obtain ⟨b, hb, bound⟩ := bound_stages h lt (lt.trans_le pc)
    (d.event_native h) (d.event_unique h)
  have ha := d.requests.domain _ _ u
  obtain ⟨s, hs, sa, sb⟩ : ∃ s, Cut (sigmaOneCof β) s ∧
      (a = s ∨ Mem a s) ∧ (b = s ∨ Mem b s) := by
    rcases compare ha hb with r | rfl | r
    · exact ⟨b, hb, .inr r, .inl rfl⟩
    · exact ⟨a, ha, .inl rfl, .inl rfl⟩
    · exact ⟨a, ha, .inl rfl, .inr r⟩
  obtain ⟨A, v, _⟩ := d.input.total s hs
  refine ⟨s, A, v, fun x y => ?_⟩
  obtain ⟨t, L, _, f, mx, _⟩ := p x y
  obtain ⟨B, w, z⟩ := ((d.input.fresh_iff f).mp mx).1
  have ht := d.input.domain _ _ w
  rcases compare ht hs with early | rfl | late
  · exact d.input.increasing _ _ _ _ w v early z
  · exact (d.input.total _ ht).unique w v ▸ z
  · have trans := (ZFSet.isOrdinal_toZFSet _).mem ht
    have at' : Mem a t := sa.elim (fun l => l.symm ▸ late)
      (fun l => trans.isTransitive.mem_trans l late)
    obtain ⟨K, k, _⟩ := d.requests.total _ ht
    have mq : Mem q K := d.requests.increasing _ _ _ _ u k at' m
    have meet : ∃ x, Mem x L ∧ Mem x (fst (snd q)) := ⟨x, mx, target.symm ▸ y⟩
    obtain ⟨r, mr, event⟩ := (d.selected h k f mq meet (fun z _ => unused z)).resolve_left (unused t)
    have key : fst q = point h (lt.trans_le (projectum_le h)) := (fst_pair _ _).trans e
    rw [key] at mr
    have tb := bound r t mr ht event
    have bt : Mem b t := sb.elim (fun l => l.symm ▸ late)
      (fun l => trans.isTransitive.mem_trans l late)
    exact (ZFSet.mem_irrefl t.val (trans.isTransitive.mem_trans tb bt)).elim

def Check (F G : Obj β → Obj β → Prop) (i : Bool) (P t : Obj β) :=
  ∃ L q, Fresh F t L ∧ Output h F G t q ∧
    (Color h i q ∨ ∀ x, Mem x L → ¬ Mem x P)

theorem Schedule.check_native (d : Schedule X E F G) (i : Bool) :
    Native2 Mem (Check h F G i) := by
  have t (j : Fin 2) := (@Term.coord (Obj β) 2 j).lift.lift
  have L := (Term.last (v := coords (α := Obj β) 2)).lift
  have b := (color_bounded h i (Term.last (v := Bind (coords (α := Obj β) 2)))).disj
    (.ball L (.neg (.mem .last (t 0).lift)))
  exact (((d.input.fresh_native h).apply (t 1) L).conj
    (((d.output_native h).apply (t 1) .last).conj (.matrix b))).ex.ex

theorem Schedule.tame (d : Schedule X E F G) (pc : projectum β ≤ sigmaOneCof β) (i : Bool) :
    Native1 Mem (positive (Piece h F G i)) := by
  have P := @Term.coord (Obj β) 1 0
  have s := (Term.last (v := coords (α := Obj β) 1)).lift
  have n := d.check_native h i
  have earlierTests := ((n.apply P.lift.lift.lift .last).forall_below_sigmaOneCof h s)
  have all := (n.apply P.lift.lift s).conj earlierTests
  have a := (d.input.native.apply s .last).conj
    ((SigmaOne.matrix (bounded_included P.lift.lift.simple Term.last.simple)).conj all)
  apply a.ex.ex.congr
  intro w
  constructor
  · rintro ⟨s, A, g, sub, current, hs, past⟩ x m
    obtain ⟨t, L, f, z⟩ := d.input.first h ((d.input.cover x).mpr ⟨s, A, g, sub _ m⟩)
    obtain ⟨⟨B, u, _⟩, first⟩ := (d.input.fresh_iff f).mp z
    have ht := d.input.domain _ _ u
    have good : Check h F G i (w 0) t := by
      rcases compare ht hs with before | rfl | after
      · exact past t before
      · exact current
      · exact (first ⟨s, A, after, g, sub _ m⟩).elim
    obtain ⟨M, q, b, v, ok⟩ := good
    obtain rfl := (d.input.fresh_total h t ht).unique f b
    exact ⟨t, L, q, f, z, v, ok.resolve_right (fun bad => bad x z m)⟩
  · intro p
    have good (t) (ht : Cut (sigmaOneCof β) t) : Check h F G i (w 0) t := by
      obtain ⟨L, f, _⟩ := d.input.fresh_total h _ ht
      obtain ⟨q, v, _⟩ := d.output_total h _ ht
      refine ⟨L, q, f, v, or_iff_not_imp_left.mpr fun no x z m => ?_⟩
      obtain ⟨u, M, r, b, y, a, c⟩ := p x m
      obtain rfl := d.input.unique_time f b z y
      obtain rfl := Value.unique (d.step_single h) v a
      exact no c
    obtain ⟨s, A, g, sub⟩ := d.bounded h pc p
    have hs := d.input.domain _ _ g
    exact ⟨s, A, g, sub, good s hs, hs, fun t m => good t (earlier m hs)⟩

end Tame

include h in
/-- When β∗ is at most the Σ₁-cofinality of β, each β-r.e. set is the disjoint
union of two β-r.e. sets whose positive support tests are themselves β-r.e. -/
theorem exists_tame_partition (pc : projectum β ≤ sigmaOneCof β) (a : Native1 Mem X) :
    ∃ Y, Partition X Y ∧ ∀ i, Native1 Mem (positive (Y i)) := by
  obtain ⟨E, n, e⟩ := names h
  obtain ⟨F, f⟩ := Tame.stages h a
  obtain ⟨G, g⟩ := Tame.stages h n.pack_pairs
  have d : Tame.Schedule X E F G := ⟨e, f, g⟩
  exact ⟨_, d.partition h, d.tame h pc⟩

end OrdinalRecursion.Splitting
