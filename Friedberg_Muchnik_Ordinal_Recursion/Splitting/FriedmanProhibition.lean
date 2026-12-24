module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanProbe

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order

universe u
variable {F : Obj height.{u} → Prop} {J T : Obj height.{u} → Obj height → Prop}
  {D A B H N W U r : Obj height.{u}} {Γ : Type (u + 1)}
  {v : Scope Γ (Obj height.{u})} {b n x : Γ → Obj height}

def Closed (D W : Obj height.{u}) :=
  ∀ r, Mem r rows → ∀ t, Mem t time → RowAt W r t →
    ∀ v, Mem v r → ∀ s, Mem s time → RowAt D r (Eval.pair v s) → ¬ Mem t s → RowAt W v s

def Accurate (F : Obj height.{u} → Prop) (D r : Obj height.{u}) :=
  ∀ v, Mem v r → ∀ s, Mem s time → ¬ F (Eval.pair v s) → RowAt D r (Eval.pair v s)

theorem Closed.copies (w : Closed D W) (c : Cut alpha r) (a : Accurate F D r) :
    Copies F r W :=
  fun v t mv mt y s ms l g => w r c s ms g v mv t mt (a v mv t mt y) l

theorem bounded_closed (hx : Term v x) : Bounded Mem v (fun w => Closed D (x w)) := by
  have r := Term.last (v := v)
  have t := Term.last (v := Bind v)
  have j := Term.last (v := Bind (Bind v))
  have z := Eval.simple_pair r.lift.lift.lift.simple (j.lift.simple_pair .last)
  have d := (z.mem (Term.param D).simple).implies
    ((Bounded.mem t.lift.lift .last).neg.implies (.rowAt hx.lift.lift.lift.lift j.lift .last))
  exact .ball (.param rows) (.ball (.param time)
    ((Bounded.rowAt hx.lift.lift r.lift t).implies (.ball r.lift (.ball (.param time) d))))

def Eligible (D A H B W : Obj height.{u}) :=
  Closed D W ∧ ∀ x, Mem x W → ¬ Mem x B ∧ (Mem x (block A) → Mem x H)

theorem bounded_eligible (hb : Term v b) (hx : Term v x) :
    Bounded Mem v (fun w => Eligible D A H (b w) (x w)) :=
  (bounded_closed hx).conj (.ball hx ((Bounded.mem .last hb.lift).neg.conj
    ((Bounded.mem .last (.param (block A))).implies (.mem .last (.param H)))))

noncomputable def candidates (D A H B N : Obj height.{u}) :=
  Long.select limit (alphabet N) (Eligible D A H B)

theorem mem_candidates :
    Mem W (candidates D A H B N) ↔ Mem W (alphabet N) ∧ Eligible D A H B W :=
  Long.mem_select limit _ (bounded_eligible (.param B) (.coord 0))

theorem simple_candidates (hb : Term v b) (hn : Term v n) :
    Simple v (fun w => candidates D A H (b w) (n w)) :=
  Long.simple_select limit (P := fun w => Eligible D A H (b w)) (simple_alphabet hn.simple)
    (bounded_eligible hb.lift .last)

structure Prohibition (F : Obj height.{u} → Prop) (D : Obj height)
    (J : Obj height → Obj height → Prop) : Prop where
  closed : ∀ U, Cut alpha U → ∀ W, Exact (fun z => ¬ F z) (block U) W → Closed D W
  strict : StrictGraph Mem J
  total : TotalOn omegaOne J
  sound : ∀ n B, J n B → ∀ z, Mem z B → F z

def Options (D A H : Obj height.{u}) (J : Obj height → Obj height → Prop) (i L : Obj height) :=
  ∃ N B, Graph omegaOne alephL i N ∧ J i B ∧ L = candidates D A H B N

theorem Prohibition.family (p : Prohibition F D J) (h : Exact (fun z => ¬ F z) (block A) H) :
    Family F (Options D A H J) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  refine ⟨?_, ?_, ?_⟩
  · have i := (@Term.coord (Obj height.{u}) 2 0).lift.lift
    have L := (@Term.coord (Obj height.{u}) 2 1).lift.lift
    have N := (Term.last (v := coords (α := Obj height.{u}) 2)).lift
    have g := (enumeration limit proper).bounded i N
    have out := L.simple.eq (simple_candidates (D := D) (A := A) (H := H) .last N)
    exact ((SigmaOne.matrix g).strict.conj ((p.strict.apply i .last).conj
      (SigmaOne.matrix out).strict)).ex.ex
  · intro i c
    obtain ⟨B, b, one⟩ := p.total _ c
    obtain ⟨j, hj, rfl⟩ := (cut_iff limit (one_lt_alpha.trans proper).le _).mp c
    refine ⟨_, ⟨segment hj, B, idx_graph hj, b, rfl⟩, ?_⟩
    rintro L ⟨N, B', g, b', rfl⟩
    obtain rfl := one B' b'
    obtain rfl := g.right_unique (idx_graph hj)
    rfl
  · rintro i hi _ ⟨N, B, g, b, rfl⟩ W w
    have e := g.right_unique (idx_graph hi)
    subst N
    refine mem_candidates.mpr ⟨(mem_words_iff (block_small (segment_cut hi))).mpr
      (fun x m => ((w x).mp m).1), p.closed _ (segment_cut hi) _ w, ?_⟩
    intro x m
    have y := ((w x).mp m).2
    exact ⟨fun k => y (p.sound _ _ b _ k), fun a => (h x).mpr ⟨a, y⟩⟩

def Simultaneous (F : Obj height.{u} → Prop) (D : Obj height)
    (J : Obj height → Obj height → Prop) :=
  ∀ T E, Native2 Mem T → (∀ i, Native2 Mem (E i)) → Sound F (Claim T) E →
    ∃ A, Cut alpha A ∧ ∀ H, Exact (fun z => ¬ F z) (block A) H →
      ∀ M, Cut alpha M → ∃ r, Included M r ∧ Cut alpha r ∧
        Success F (wholeRow r) ∧ Accurate F D r ∧
        ∀ n, ∀ h : n < omegaOne, Mem r (segment h) →
          ∀ B, J (idx h) B → ∀ U : Bool → Obj height,
            (∀ i, Mem (U i) (alphabet (segment h))) →
            ∀ z, Mem z (segment h) → Output T (wholeRow r) (Eval.pair (U false) (U true)) z →
              ¬ ∀ i, Avoidance (E i) (segment h) (candidates D A H B (segment h)) r (U i)

theorem exclusion_of_simultaneous (f : Matrix F) (p : Prohibition F D J)
    (s : Simultaneous F D J) : Exclusion F := by
  intro T E t e sound
  obtain ⟨R, g, q⟩ := strict_claim t
  obtain ⟨A, ca, probes⟩ := s R E g e (by
    have eq : Claim R = T := funext fun a => funext fun b => propext (q a b).symm
    rw [eq]
    exact sound)
  obtain ⟨H, h⟩ := f.maximum ca
  refine ⟨_, p.family h, ?_⟩
  intro M c
  obtain ⟨r, l, cr, yes, a, no⟩ := probes H h M c
  refine ⟨r, l, cr, yes, ?_⟩
  intro U b valid
  obtain ⟨z, cz, out⟩ := (q _ _).mp b
  obtain ⟨i, hi, m⟩ := cut_bound cr
  obtain ⟨j, hj, d⟩ := cut_bound cz
  choose u hu bound using fun i => (valid i).bound
  refine ⟨_, max_lt (max_lt hi hj) (max_lt (hu false) (hu true)), ?_⟩
  rintro n hn le _ ⟨N, B, w, j', rfl⟩
  obtain rfl := w.right_unique (idx_graph hn)
  have v := max_le_iff.mp le
  have mr := segment_incl hi hn (max_le_iff.mp v.1).1 _ m
  have mz := segment_incl hj hn (max_le_iff.mp v.1).2 _ d
  refine ⟨fun W y => (mem_candidates.mp y).2.1.copies cr a,
    no n hn mr _ j' U ?_ z mz out⟩
  intro k
  have small : u k ≤ n := by
    cases k
    · exact (max_le_iff.mp v.2).1
    · exact (max_le_iff.mp v.2).2
  exact (mem_words_iff (block_small (segment_cut hn))).mpr
    (fun _ x => block_incl (segment_incl (hu k) hn small) _ (bound k _ x))

end
end OrdinalRecursion.Splitting.Friedman
