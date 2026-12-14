module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Fields
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.EventCodes
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Regions

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {Y B C M I X R K : Γ → Obj β}

noncomputable def branch (p : Prop) (x y : Obj β) : Obj β := by
  classical
  exact if p then x else y

theorem simple_branch {p : Γ → Prop} (q : Bounded Mem v p)
    (x : Simple v X) (y : Simple v Y) :
    Simple v (fun w => branch (p w) (X w) (Y w)) := by
  intro Δ s f a b m
  have t := q.subst a
  refine ((t.implies (x a m)).conj (t.neg.implies (y a m))).congr ?_
  intro w
  by_cases e : p (f w) <;> simp [branch, e]

namespace Labels

variable (t : Labels h l ρ)

noncomputable def sourceAt (y b : Obj β) : Obj β :=
  lookup h (Decision.two h) (t.ValidSide y b)

theorem simple_sourceAt (y : Simple v Y) (b : Simple v B) :
    Simple v (fun w => t.sourceAt (Y w) (B w)) :=
  Simple.lookup h (p := fun w => t.ValidSide (Y w) (B w))
    (Term.param (Decision.two h)).simple
    (t.bounded_validSide y.lift b.lift Term.last.simple)

theorem sourceAt_eq {y : Block β} {b : Set.Iio ρ} (q : t.Valid y b) :
    t.sourceAt (blockObj h y) (t.labelObj b) = boolObj h (t.source y b) :=
  lookup_eq h (Short.bit_mem _ _) (t.validSide_iff.mpr ⟨q, rfl⟩)
    (fun _ _ p => (t.validSide_iff.mp p).2)

def Copies (y b c m i : Obj β) : Prop :=
  ∀ n, Cut (OrdinalRecursion.kappa β) n → (Mem n m ∨ n = m) → ∀ a, Mem a b →
    Mem (t.bitAt n a) (t.reportAt y b (t.sourceAt y b)) → Mem (t.bitAt n a) (t.reportAt y c i)

def InHit (y b m i x : Obj β) : Prop :=
  ∃ c, Cut ρ c ∧ t.ValidSide y c i ∧ Mem b c ∧ Mem (t.bitAt m b) (t.reportAt y c i) ∧
    t.Copies y b c m i ∧ Row h y c (zeroObj h) x

theorem hit_domain {y b m i x : Obj β} (q : t.InHit y b m i x) :
    Addresses.Domain h (projectum β) x := by
  obtain ⟨_, _, _, _, _, _, r⟩ := q
  exact r.domain

theorem bounded_copies (y : Simple v Y) (b : Simple v B) (c : Simple v C)
    (m : Simple v M) (i : Simple v I) :
    Bounded Mem v (fun w => t.Copies (Y w) (B w) (C w) (M w) (I w)) := by
  have n := (Term.last (v := v)).simple
  have bit := t.simple_bitAt n.lift Term.last.simple
  have g := t.simple_reportAt y b (t.simple_sourceAt y b)
  have f := t.simple_reportAt y c i
  let k := point h ((kappa_spec h).1.trans_lt (l.proper h))
  exact (Term.param k).simple.ball (((n.mem m.lift).disj (n.eq m.lift)).implies
    (b.lift.ball ((bit.mem g.lift.lift).implies (bit.mem f.lift.lift))))

theorem bounded_inHit (y : Simple v Y) (b : Simple v B) (m : Simple v M)
    (i : Simple v I) (x : Simple v X) :
    Bounded Mem v (fun w => t.InHit (Y w) (B w) (M w) (I w) (X w)) := by
  have c := (Term.last (v := v)).simple
  have a := (t.simple_bitAt m b).lift.mem (t.simple_reportAt y.lift c i.lift)
  have d := t.bounded_copies y.lift b.lift c m.lift i.lift
  have r := bounded_row h l y.lift c (Term.param (zeroObj h)).simple x.lift
  exact (Term.param (point h t.card.1)).simple.bex ((t.bounded_validSide y.lift c i.lift).conj
    ((b.lift.mem c).conj (a.conj (d.conj r))))

noncomputable def hit (y b m i : Obj β) : Obj β :=
  Classical.choose (Bounded.separate (p := t.InHit y b m i)
    (t.bounded_inHit (Term.param y).simple (Term.param b).simple (Term.param m).simple
      (Term.param i).simple (Term.coord 0).simple) (point h (l.proper h)))

theorem hit_spec {x y b m i : Obj β} :
    Mem x (t.hit y b m i) ↔ Cut (projectum β) x ∧ t.InHit y b m i x :=
  Classical.choose_spec (Bounded.separate (p := t.InHit y b m i)
    (t.bounded_inHit (Term.param y).simple (Term.param b).simple (Term.param m).simple
      (Term.param i).simple (Term.coord 0).simple) (point h (l.proper h))) x

theorem mem_hit {x y b m i : Obj β} : Mem x (t.hit y b m i) ↔ t.InHit y b m i x :=
  t.hit_spec.trans (and_iff_right_of_imp fun q => Addresses.within h l le_rfl (t.hit_domain q))

theorem simple_hit (y : Simple v Y) (b : Simple v B) (m : Simple v M) (i : Simple v I) :
    Simple v (fun w => t.hit (Y w) (B w) (M w) (I w)) :=
  (Term.param (point h (l.proper h))).simple.of_filter
    (t.bounded_inHit y.lift b.lift m.lift i.lift Term.last.simple) (fun _ _ => t.hit_spec)

noncomputable def region (k y b m r i : Obj β) : Obj β :=
  branch (k = Eval.tag h 0) (block h l y)
    (branch (k = Eval.tag h 1) (row h l y b (zeroObj h))
      (branch (k = Eval.tag h 2) (t.hit y b m i)
        (branch (k = Eval.tag h 3) (tail h l y m) (row h l y b r))))

theorem simple_region (k : Simple v K) (y : Simple v Y) (b : Simple v B)
    (m : Simple v M) (r : Simple v R) (i : Simple v I) :
    Simple v (fun w => t.region (K w) (Y w) (B w) (M w) (R w) (I w)) :=
  simple_branch (k.eq (Term.param _).simple) (simple_block h l y)
    (simple_branch (k.eq (Term.param _).simple) (simple_row h l y b (Term.param _).simple)
      (simple_branch (k.eq (Term.param _).simple) (t.simple_hit y b m i)
        (simple_branch (k.eq (Term.param _).simple) (simple_tail h l y m) (simple_row h l y b r))))

theorem region_domain {k y b m r i x : Obj β} (a : Mem x (t.region k y b m r i)) :
    Addresses.Domain h (projectum β) x := by
  unfold region branch at a
  split at a
  · exact ((mem_block h l).mp a).domain
  split at a
  · exact ((mem_row h l).mp a).domain
  split at a
  · exact t.hit_domain (t.mem_hit.mp a)
  split at a
  · exact ((mem_tail h l).mp a).domain
  · exact ((mem_row h l).mp a).domain

theorem region_zero (y b m r i : Obj β) :
    t.region (Eval.tag h 0) y b m r i = block h l y := by simp [region, branch]

theorem region_one (y b m r i : Obj β) :
    t.region (Eval.tag h 1) y b m r i = row h l y b (zeroObj h) := by
  simp [region, branch, Eval.tag_eq]

theorem region_two (y b m r i : Obj β) :
    t.region (Eval.tag h 2) y b m r i = t.hit y b m i := by
  simp [region, branch, Eval.tag_eq]

theorem region_three (y b m r i : Obj β) :
    t.region (Eval.tag h 3) y b m r i = tail h l y m := by
  simp [region, branch, Eval.tag_eq]

theorem region_four (y b m r i : Obj β) :
    t.region (Eval.tag h 4) y b m r i = row h l y b r := by
  simp [region, branch, Eval.tag_eq]

end Labels
end
end OrdinalRecursion.Long
