module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelTests
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanMatrix

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {D X Y L P Q J U T : Obj height.{u}} {F : Obj height.{u} → Prop}
  {Γ : Type (u+1)} {v : Scope Γ (Obj height.{u})}
  {p q t : Γ → Obj height}

theorem time_inclusion (m : Mem T time) : Included T time :=
  fun _ e => Cut.of_mem (δ := omegaOne) m e

theorem compare_time (a : Mem X time) (b : Mem Y time) : Included X Y ∨ Included Y X := by
  rcases Tame.compare (δ := omegaOne) a b with e|rfl|e
  · exact .inl fun _ m => ((ZFSet.isOrdinal_toZFSet omegaOne).mem b).isTransitive.mem_trans m e
  · exact .inl fun _ m => m
  · exact .inr fun _ m => ((ZFSet.isOrdinal_toZFSet omegaOne).mem a).isTransitive.mem_trans m e

theorem maximum_agree (x : Exact (fun z => ¬ F z) (block J) X)
    (s : Included D (block J)) : Agree D (bit true X) (fun z => ¬ F z) :=
  fun z m => (x z).trans (and_iff_right (s z m))

theorem rectangle_agree (r : Rectangle F U T Y) (s : Included D (productObj U T)) :
    Agree D (bit false Y) (fun z => ¬ F z) :=
  fun z m => not_congr ((r.2.2 z).trans (and_iff_right (s z m)))

theorem Agree.flip {A B : Obj height.{u} → Prop} (e : Agree D A B) : Agree D B A :=
  fun z m => (e z m).symm

theorem Forward.sound (l : Included L rows) (d : Forward L P Q) (g : Pass L F Q) :
    Pass L F P := by
  obtain ⟨⟨U, m, p⟩, v⟩ := d
  obtain ⟨⟨V, _, q⟩, w⟩ := g
  refine ⟨⟨U, m, p⟩, fun r a k b c => ?_⟩
  obtain ⟨u, e, f, s, t⟩ := v r a
  have h := w u e k b (included_trans c f)
  have i := (p _ a).2.1
  have j := (q _ e).2.1
  exact Lex.trans (rectangle (l _ b) i) (t _ b c)
    (h.truncate (rectangle (l _ b) j) (initial_product i s))

theorem forward_of_close (p : ValidList L P J) (e : Pass L F P)
    (x : Exact (fun z => ¬ F z) (block J) X) (a : Close X J Q) :
    Forward L P Q := by
  refine ⟨⟨J, p⟩, fun r m => ?_⟩
  obtain ⟨_, d, v⟩ := p.2 r m
  obtain ⟨u, b, c, t, s⟩ := a _ d
  refine ⟨u, b, included_trans v c, t, fun k y h => ?_⟩
  have g := included_trans h v
  have eq := maximum_agree x (incl_prod g (time_inclusion d))
  exact (e.2 _ m _ y h).right fun z n =>
    (eq z n).symm.trans (s _ (incl_prod g (fun _ l => l) _ n)).symm

def Checks (L X J T Y P : Obj height.{u}) :=
  ∀ r, Mem r P → ∀ k, Mem k L → Included k (fst r) →
    (Included k J → Lex (productObj k (date r)) (bit true (word r)) (bit true X)) ∧
    (Included J k →
      (Included (date r) T ∧ Lex (productObj k (date r)) (bit true (word r)) (bit false Y)) ∨
      (Included T (date r) ∧ Lex (productObj k T) (bit true (word r)) (bit false Y)))

theorem bounded_checks (L X J : Obj height.{u}) (a : Simple v t) (b : Simple v q) (e : Simple v p) :
    Bounded Mem v (fun w => Checks L X J (t w) (q w) (p w)) := by
  have r := (Term.last (v := v)).lift.simple
  have k := (Term.last (v := Bind v)).simple
  have g := (Term.param (v := Bind (Bind v)) J).simple
  have d := simple_date r
  have dp := Long.simple_product k d
  have i := bounded_lex true dp (simple_word r) (Term.param X).simple
  have m := (bounded_included d a.lift.lift).conj
    (bounded_lex false dp (simple_word r) b.lift.lift)
  have n := (bounded_included a.lift.lift d).conj
    (bounded_lex false (Long.simple_product k a.lift.lift) (simple_word r) b.lift.lift)
  exact e.ball ((Term.param L).simple.ball ((bounded_included k (simple_fst r)).implies
    (((bounded_included k g).implies i).conj ((bounded_included g k).implies (m.disj n)))))

def LocalTest (L X J : Obj height.{u}) (F : Obj height → Prop) (P : Obj height) :=
  ∃ U T Y, ValidList L P U ∧ Rectangle F U T Y ∧ ¬ CloseAt X J T P ∧ Checks L X J T Y P

theorem local_strict (f : Matrix F) (L X J : Obj height.{u}) :
    StrictPredicate Mem (LocalTest L X J F) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  let c := coords (α := Obj height.{u}) 1
  have p := (@Term.coord (Obj height.{u}) 1 0).lift.lift.lift.simple
  have U := (Term.last (v := c)).lift.lift
  have T := (Term.last (v := Bind c)).lift
  have Y := Term.last (v := Bind (Bind c))
  have n := (bounded_close X J T.simple p).neg.conj (bounded_checks L X J T.simple Y.simple p)
  exact ((SigmaOne.matrix (bounded_valid_list L p U.simple)).strict.conj
    ((f.strict U T Y).conj (SigmaOne.matrix n).strict)).ex.ex.ex

end OrdinalRecursion.Splitting.Friedman.Levels
