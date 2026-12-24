module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelRowRanks

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels.SingleLevel

open Ordinal Order High Eval

universe u

variable {L G K V R D S T U W X Y Z P Q e : Obj height.{u}}
  {Γ : Type (u+1)} {v : Scope Γ (Obj height.{u})} {r k w x b z : Γ → Obj height}
  {F : Obj height.{u} → Prop}

noncomputable def through (t : Obj height.{u}) := lookup limit time (SuccessorGraph t)

theorem simple_through (a : Simple v x) : Simple v (fun w => through (x w)) :=
  Simple.lookup limit (p := fun w => SuccessorGraph (x w)) (Term.param time).simple
    (bounded_next a.lift Term.last.simple)

theorem through_eq (d : Mem T time) : through T = Scale.step T :=
  lookup_eq limit (next_in_time d) (Scale.step_eq.mpr rfl) (fun _ _ a => (Scale.step_eq.mp a).symm)

/-- Only the coded level itself is compared, through the indicated time. -/
def rejects (L : Obj height.{u}) (F : Obj height → Prop) (z : Obj height) :=
  Mem z (block rows) ∧ ∃ e, Mem e (alphabet L) ∧ RowCode (fst z) (fst e) (snd e) ∧
    ¬ Lex (productObj (fst e) (through (snd z))) (bit true (snd e)) (fun i => ¬ F i)

theorem rejects_iff (a : Mem K L) (r : RowCode R K V) (d : Mem T time) :
    rejects L F (pair R T) ↔
      ¬ Lex (productObj K (Scale.step T)) (bit true V) (fun i => ¬ F i) := by
  simp only [rejects, fst_pair, snd_pair, through_eq d]
  constructor
  · rintro ⟨_, e, _, c, b⟩
    obtain ⟨p, q⟩ := c.unique r
    rwa [p, q] at b
  · intro b
    refine ⟨productObj_iff.mpr ⟨R, T, rfl, r.below, d⟩, pair K V,
      productObj_iff.mpr ⟨_, _, rfl, a, (mem_words.mp r.2.1).1⟩, ?_⟩
    rw [fst_pair, snd_pair]
    exact ⟨r,b⟩

theorem bounded_rejects (L : Obj height.{u}) (a : Simple v z) (p : Simple v x) :
    Bounded Mem v (fun s => rejects L (fun i => Mem i (x s)) (z s)) := by
  have e := (Term.last (v := v)).simple
  have n := bounded_row_code (simple_fst a.lift) (simple_fst e) (simple_snd e)
  have t := simple_through (simple_snd a.lift)
  have m := (bounded_lex false (Long.simple_product (simple_fst e) t)
    (simple_snd e) p.lift).neg
  exact (a.mem (Term.param (block rows)).simple).conj
    ((Term.param (alphabet L)).simple.bex (n.conj m))

noncomputable def grid (L U b Y : Obj height.{u}) :=
  Long.select limit (productObj U b) (rejects L (fun i => Mem i Y))

theorem simple_grid (L : Obj height.{u}) (a : Simple v k) (d : Simple v b) (p : Simple v x) :
    Simple v (fun s => grid L (k s) (b s) (x s)) :=
  Long.simple_select limit (P := fun s => rejects L (fun i => Mem i (x s)))
    (Long.simple_product a d) (bounded_rejects L Term.last.simple p.lift)

theorem RowCode.within (c : RowCode R K V) (u : Mem U rows) (a : Mem R U) : Included K U :=
  included_trans c.width (fun _ e =>
    ((ZFSet.isOrdinal_toZFSet alpha).mem u).isTransitive.mem_trans e a)

theorem within_grid (a : Mem Z (productObj U T)) (r : Rectangle F U T Y) :
    rejects L (fun x => Mem x Y) Z ↔ rejects L F Z := by
  obtain ⟨p, s, rfl, b, t⟩ := productObj_iff.mp a
  apply and_congr_right
  intro _
  refine exists_congr fun e => and_congr_right fun _ => and_congr_right fun m => not_congr ?_
  rw [fst_pair] at m
  rw [snd_pair, through_eq (time_inclusion r.2.1 _ t)]
  have g := rectangle_agree r (incl_prod (m.within r.1 b)
    (next_included r.2.1 t (Scale.step_eq.mpr rfl)))
  exact ⟨fun p => p.right g, fun p => p.right g.flip⟩

theorem grid_correct (L : Obj height.{u}) (r : Rectangle F U T Y) :
    Rectangle (rejects L F) U T (grid L U T Y) := by
  refine ⟨r.1, r.2.1, fun z => ?_⟩
  exact (Long.mem_select limit _ (bounded_rejects L (Term.coord 0).simple
    (Term.param Y).simple)).trans (and_congr_right fun m => within_grid m r)

theorem rejects_matrix (L : Obj height.{u}) (f : Matrix F) : Matrix (rejects L F) := by
  refine ⟨fun _ m => m.1, fun u t a b => ?_, ?_⟩
  · obtain ⟨y, r⟩ := f.exists_table u t a b
    exact ⟨_, grid_correct L r⟩
  intro Γ v u t z a b c
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have n := simple_grid L a.lift.simple b.lift.simple Term.last.simple
  refine ((f.strict a.lift b.lift .last).conj
    (SigmaOne.matrix (c.lift.simple.eq n)).strict).ex.congr ?_
  intro w
  constructor
  · rintro ⟨y, r, e⟩
    rw [e]
    exact grid_correct L r
  · intro r
    obtain ⟨y, p⟩ := f.exists_table _ _ r.1 r.2.1
    exact ⟨y, p, Exact.unique r.2.2 (grid_correct L p).2.2⟩

end OrdinalRecursion.Splitting.Friedman.Levels.SingleLevel
