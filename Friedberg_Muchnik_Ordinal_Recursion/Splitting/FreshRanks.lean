module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RankCoding
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RankedSlices
public import Friedberg_Muchnik_Ordinal_Recursion.Addresses.Sections

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Eval OrderType Matched

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)
    {X D : Obj β → Prop} {N U : Obj β → Obj β → Prop} {P L Y : Obj β}

namespace Matched

def BatchRanks (P L Y G : Obj β) :=
  ∀ i, Cut (projectum β) i → ∀ x, Mem x P →
    (RowAt G i x ↔ ∃ k, Mem k Y ∧ RowAt L k x ∧ Index Y k i)

include h l in
theorem batch_exists (P L Y : Obj β) : ∃ G, BatchRanks P L Y G := by
  let I := point h (l.proper h)
  let R := fun i x => Mem i I ∧ Mem x P ∧ ∃ k, Mem k Y ∧ RowAt L k x ∧ Index Y k i
  have b : Bounded Mem (coords 2) (fun w => R (w 0) (w 1)) := by
    have a := @Term.coord (Obj β) 2
    exact .conj (.mem (a 0) (.param I)) <| .conj (.mem (a 1) (.param P)) <|
      (Term.param Y).simple.bex ((Bounded.rowAt (.param L) .last (a 1).lift).conj
        (bounded_index h l (.param Y) .last (a 0).lift))
  obtain ⟨G, _, g⟩ := internal_relation (E := R) (X := I) (Y := P) b
    (fun _ _ m => ⟨m.1, m.2.1⟩)
  exact ⟨G, fun i ci x mx => (g i x).trans
    ((and_iff_right ci).trans (and_iff_right mx))⟩

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a d g : Γ → Obj β}

include h l in
theorem bounded_batch (P : Obj β) (w : Term v a) (t : Term v d) (r : Term v g) :
    Bounded Mem v (fun u => BatchRanks P (a u) (d u) (g u)) := by
  have i := Term.last (v := v)
  have x := Term.last (v := Bind v)
  have b := (Bounded.rowAt w.lift.lift.lift .last x.lift).conj
    (bounded_index h l t.lift.lift.lift .last i.lift.lift)
  have eq := Pairing.bounded_equiv (Bounded.rowAt r.lift.lift i.lift x) (t.lift.lift.simple.bex b)
  exact (Term.param (point h (l.proper h))).simple.ball ((Term.param P).simple.ball eq)

def AllRanks (U : Obj β → Obj β → Prop) (P G : Obj β) :=
  ∃ s L Y, Tame.Fresh U s L ∧ Slice P L Y ∧ BatchRanks P L Y G

include h l in
theorem fresh_ranks (n : Presentation N) (u : Tame.Stages (Tame.Requests N) U)
    (r : ¬ ShortSlices (Tame.Fresh U) P) : RichRanks P (point h (l.proper h)) (AllRanks U P) := by
  have d := Scan.of_stages h n u
  constructor
  · have k := (@Term.coord (Obj β) 1 0).lift.lift.lift
    have s := (Term.last (v := coords (α := Obj β) 1)).lift.lift
    have L := (Term.last (v := Bind (coords (α := Obj β) 1))).lift
    have t := (bounded_slice h l (.param P) L .last).conj (bounded_batch h l P L .last k)
    exact ((d.native.apply s L).conj (.matrix t)).ex.ex.ex
  · rintro G H i j x ⟨s, L, Y, f, a, b⟩ ⟨t, M, Z, g, c, q⟩ ci cj m u' v'
    obtain ⟨k, _, z, e⟩ := (b i ci x m).1 u'
    obtain ⟨k', _, z', e'⟩ := (q j cj x m).1 v'
    obtain rfl := (n.inverse x).unique (d.label f z) (d.label g z')
    obtain rfl := u.unique_time f g z z'
    obtain rfl := (d.total s (d.domain _ _ f)).unique f g
    obtain rfl : Y = Z := obj_ext fun x => (a x).trans (c x).symm
    exact e.unique h l e'
  · intro x m
    obtain ⟨k, w⟩ := n.list.onto x
    obtain ⟨s, L, f, z⟩ := (d.cover (pair k x)).1 ⟨k, x, rfl, w⟩
    obtain ⟨Y, y⟩ := slice_exists h l P L
    obtain ⟨G, g⟩ := batch_exists h l P L Y
    have a : Mem k Y := (y _).2 ⟨n.list.domain _ _ w, x, m, z⟩
    obtain ⟨i, e, _⟩ := index_total h l y.below a
    have c := (e.cuts h l).2.1
    exact ⟨G, i, ⟨s, L, Y, f, y, g⟩, c, (g i c x m).2 ⟨k, a, z, e⟩⟩
  · intro B m
    obtain ⟨s, L, Y, f, y, a⟩ := Classical.byContradiction
      (fun z : ¬ Reaches (Tame.Fresh U) P B => r ⟨B, m, z⟩)
    obtain ⟨G, g⟩ := batch_exists h l P L Y
    refine ⟨G, ⟨s, L, Y, f, y, g⟩, fun i c => ?_⟩
    obtain ⟨k, t, e⟩ := a i c
    obtain ⟨_, x, mx, z⟩ := (y _).1 t
    exact ⟨x, mx, (g i (e.cuts h l).2.1 x mx).2 ⟨k, t, z, e⟩⟩

end Matched

include h l in
theorem modify_strict_cofinalities (a : Native1 Mem X) (n : Native1 Mem D)
    (m : Native1 Mem (fun x => ¬ D x)) (wk : Weak Mem (diagonal h) D) (q : ¬ Strong Mem X D) :
    ∃ P R, positive X P ∧ Partition (fun x => Mem x P) R ∧
      (∀ i, Native1 Mem (fun x => ¬ R i x) ∧ SameDegree (R i) D) ∧
      ∀ Y, Partition X Y →
        ∀ i, SameDegree (fun x => (Y i x ∧ ¬ Mem x P) ∨ R i x) (join h D (Y i)) := by
  obtain ⟨N, v⟩ := presentation h l.1.le
  obtain ⟨U, u⟩ := Tame.stages h v.native.pack_pairs
  have d := Scan.of_stages h v u
  have z : ∃ P, positive X P ∧ ¬ ShortSlices (Tame.Fresh U) P := by
    by_contra no
    apply q
    apply (strong_iff_strict_positive h n m wk a).2
    apply (d.strict h l a).congr
    intro w
    exact and_iff_right_of_imp (fun p => Classical.byContradiction fun k => no ⟨_, p, k⟩)
  obtain ⟨P, p, e⟩ := z
  obtain ⟨R, r, f⟩ := half_jump_ranks h l.1 (l.proper h) n m wk (fresh_ranks h l v u e)
  exact ⟨P, R, p, r, f, fun _ y i => modification_degree h (f i).2 (fun _ => r.subset i)
    (partition_piece_le_half h n m wk p y i)⟩

end OrdinalRecursion.Splitting
