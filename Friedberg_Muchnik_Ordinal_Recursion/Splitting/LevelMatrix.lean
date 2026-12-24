module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelCodes
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelOffers

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {L G K V R S T U W X Y Z : Obj height.{u}} {Γ : Type (u+1)}
  {v : Scope Γ (Obj height.{u})} {r k w x b z : Γ → Obj height}
  {F : Obj height.{u} → Prop}

noncomputable def book (L : Obj height.{u}) :=
  productObj L (productObj (space limit proper) time)

def Match (L G z e : Obj height.{u}) :=
  Code L G (fst z) (fst e) (word e) ∧ SuccessorGraph (snd z) (date e)

def Fails (L : Obj height.{u}) (F : Obj height → Prop) (e : Obj height) :=
  ∃ k, Mem k L ∧ Included k (fst e) ∧
    ¬ Lex (productObj k (date e)) (bit true (word e)) (fun x => ¬ F x)

/-- For a row coding a word, reject a cell if some earlier allowed width
already fails the lexicographic comparison through that cell's time. -/
def test (L G : Obj height.{u}) (F : Obj height → Prop) (z : Obj height) :=
  Mem z (block rows) ∧ ∃ e, Mem e (book L) ∧ Match L G z e ∧ Fails L F e

theorem bounded_match (L G : Obj height.{u}) (a : Simple v z) (p : Simple v x) :
    Bounded Mem v (fun s => Match L G (z s) (x s)) :=
  (bounded_code L G (simple_fst a) (simple_fst p) (simple_word p)).conj
    (bounded_next (simple_snd a) (simple_date p))

theorem bounded_test (L G : Obj height.{u}) (a : Simple v z) (p : Simple v x) :
    Bounded Mem v (fun s => test L G (fun i => Mem i (x s)) (z s)) := by
  have e := (Term.last (v := v)).simple
  have i := (Term.last (v := Bind v)).simple
  have m := (bounded_lex false (Long.simple_product i (simple_date e.lift))
    (simple_word e.lift) p.lift.lift).neg
  have n := (Term.param L).simple.bex ((bounded_included i (simple_fst e.lift)).conj m)
  exact (a.mem (Term.param (block rows)).simple).conj
    ((Term.param (book L)).simple.bex ((bounded_match L G a.lift e).conj n))

noncomputable def table (L G U b Y : Obj height.{u}) :=
  Long.select limit (productObj U b) (test L G (fun i => Mem i Y))

theorem simple_table (L G : Obj height.{u}) (a : Simple v k) (d : Simple v b) (p : Simple v x) :
    Simple v (fun s => table L G (k s) (b s) (x s)) :=
  Long.simple_select limit (P := fun s => test L G (fun i => Mem i (x s)))
    (Long.simple_product a d) (bounded_test L G Term.last.simple p.lift)

theorem Match.within (a : Mem Z (productObj U T)) (u : Mem U rows)
    (t : Mem T time) (m : Match L G Z W) :
    Included (fst W) U ∧ Included (date W) T := by
  obtain ⟨r, s, rfl, h, j⟩ := productObj_iff.1 a
  have d := m.1.width
  rw [fst_pair] at d
  have n := m.2
  rw [snd_pair] at n
  exact ⟨included_trans d (fun _ e =>
    ((ZFSet.isOrdinal_toZFSet alpha).mem u).isTransitive.mem_trans e h),
    next_included t j n⟩

theorem within_test (a : Mem Z (productObj U T)) (r : Rectangle F U T Y) :
    test L G (fun x => Mem x Y) Z ↔ test L G F Z := by
  apply and_congr_right
  intro _
  refine exists_congr fun e => and_congr_right fun _ => and_congr_right fun m => ?_
  obtain ⟨l, h⟩ := m.within a r.1 r.2.1
  refine exists_congr fun k => and_congr_right fun _ => and_congr_right fun i => not_congr ?_
  have g := rectangle_agree r (incl_prod (included_trans i l) h)
  exact ⟨fun p => p.right g, fun p => p.right g.flip⟩

theorem table_correct (L G : Obj height.{u}) (r : Rectangle F U T Y) :
    Rectangle (test L G F) U T (table L G U T Y) := by
  refine ⟨r.1, r.2.1, fun z => ?_⟩
  exact (Long.mem_select limit _ (bounded_test L G (Term.coord 0).simple
    (Term.param Y).simple)).trans (and_congr_right fun m => within_test m r)

theorem test_matrix (L G : Obj height.{u}) (f : Matrix F) : Matrix (test L G F) := by
  refine ⟨fun _ m => m.1, fun u t a b => ?_, ?_⟩
  · obtain ⟨y, r⟩ := f.exists_table u t a b
    exact ⟨_, table_correct L G r⟩
  intro Γ v u t z a b c
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have n := simple_table L G a.lift.simple b.lift.simple Term.last.simple
  refine ((f.strict a.lift b.lift .last).conj
    (SigmaOne.matrix (c.lift.simple.eq n)).strict).ex.congr ?_
  intro w
  constructor
  · rintro ⟨y, r, e⟩
    rw [e]
    exact table_correct L G r
  · intro r
    obtain ⟨y, p⟩ := f.exists_table _ _ r.1 r.2.1
    exact ⟨y, p, Exact.unique r.2.2 (table_correct L G p).2.2⟩

end OrdinalRecursion.Splitting.Friedman.Levels
