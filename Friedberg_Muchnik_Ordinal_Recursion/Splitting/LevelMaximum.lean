module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelBounds

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {L K V U N X P T W z : Obj height.{u}} {F : Obj height.{u} → Prop}
  {E : Obj height.{u} → Obj height → Prop} {Γ : Type (u + 1)} {v : Scope Γ (Obj height.{u})}
  {a b p x t : Γ → Obj height}

noncomputable def grid (U N : Obj height.{u}) := productObj (words (block U)) N

theorem grid_small (m : Cut alpha U) (n : Cut alpha N) : (grid U N).val ∈ S alpha := by
  obtain ⟨j, hj, rfl⟩ := (cut_iff limit proper.le _).mp n
  exact (S_rudClosed _).prod (words_small (block_small m)) ((toZFSet_mem_S alpha_limit).mpr hj)

theorem simple_grid (u : Simple v a) (n : Simple v b) :
    Simple v (fun w => grid (a w) (b w)) :=
  Long.simple_product (simple_words (simple_block u)) n

def Check (U N T X : Obj height.{u}) :=
  Mem X (words (block U)) ∧ (∃ z, Mem z N ∧ RowAt T X z) ∧
  ∀ W, Mem W (words (block U)) → ∀ z, Mem z N → RowAt T W z →
    Lex (block U) (bit true W) (bit true X)

theorem bounded_check (u : Simple v a) (n : Simple v b) (r : Simple v t) (y : Simple v x) :
    Bounded Mem v (fun w => Check (a w) (b w) (t w) (x w)) := by
  have w := simple_words (simple_block u)
  have s := (Term.last (v := v)).simple
  have m := (simple_pair s.lift Term.last.simple).mem r.lift.lift
  exact (y.mem w).conj ((n.bex ((simple_pair y.lift s).mem r.lift)).conj
    (w.ball (n.lift.ball (m.implies
      (bounded_lex true (simple_block u.lift.lift) s.lift y.lift.lift)))))

def Verified (E : Obj height.{u} → Obj height → Prop) (U N X : Obj height) :=
  Cut alpha U ∧ Cut alpha N ∧ Mem X (words (block U)) ∧
  (∃ z, Mem z N ∧ Output E U X z) ∧
  ∀ W, Mem W (words (block U)) → ∀ z, Mem z N → Output E U W z →
    Lex (block U) (bit true W) (bit true X)

def Rejection (E : Obj height.{u} → Obj height → Prop) (U r : Obj height) :=
  E (pair U (fst r)) (snd r)

theorem rejection_native (n : Native2 Mem E) : Native2 Mem (Rejection E) := by
  have a := (@Term.coord (Obj height.{u}) 2 0).simple
  have b := (@Term.coord (Obj height.{u}) 2 1).simple
  exact n.on_simple (simple_pair a (simple_fst b)) (simple_snd b)

theorem check_iff (u : Cut alpha U) (n : Cut alpha N)
    (e : Exact (fun r => ¬ Rejection E U r) (grid U N) T) :
    Check U N T X ↔ Verified E U N X := by
  have o (Y z) (m : Mem Y (words (block U))) (r : Mem z N) :
      RowAt T Y z ↔ Output E U Y z := by
    rw [RowAt, e, grid, and_iff_right (productObj_iff.mpr ⟨Y, z, rfl, m, r⟩)]
    simp only [Rejection, fst_pair, snd_pair, Output]
  constructor
  · rintro ⟨m, ⟨z, h, r⟩, g⟩
    exact ⟨u, n, m, ⟨z, h, (o _ _ m h).1 r⟩, fun W k t v d => g _ k _ v ((o _ _ k v).2 d)⟩
  · rintro ⟨_, _, m, ⟨z, h, r⟩, g⟩
    exact ⟨m, ⟨z, h, (o _ _ m h).2 r⟩, fun W k t v d => g _ k _ v ((o _ _ k v).1 d)⟩

theorem verified_strict (n : Native2 Mem E) (u : Term v a) (k : Term v b) (y : Term v x) :
    SigmaTwo Mem v (fun w => Verified E (a w) (b w) (x w)) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  obtain ⟨R, r, o⟩ := words_trace (rejection_native n) false
  have d := simple_grid u.simple k.simple
  have q := r u.lift.lift (Term.last (v := v)).lift .last
  have c := bounded_check u.lift.lift.simple k.lift.lift.simple Term.last.simple y.lift.lift.simple
  have p := ((SigmaOne.matrix (Term.last.simple.eq d.lift)).strict.conj
    (q.conj (SigmaOne.matrix c).strict).ex).ex
  have l := (Bounded.cut limit proper.le u).conj (Bounded.cut limit proper.le k)
  refine ((SigmaOne.matrix l).strict.conj p).congr ?_
  intro w
  constructor
  · rintro ⟨⟨h, j⟩, M, eq, T, t, check⟩
    change M = grid (a w) (b w) at eq
    subst M
    exact (check_iff h j (((o _ (grid_small h j) _).2 T).mp t)).1 check
  · intro g
    obtain ⟨⟨T, t, _⟩, e⟩ := o _ (grid_small g.1 g.2.1) (a w)
    exact ⟨⟨g.1, g.2.1⟩, _, rfl, T, t, (check_iff g.1 g.2.1 ((e _).1 t)).2 g⟩

theorem verified_iff (u : Cut alpha U) (n : Cut alpha N) (m : Mem U L)
    (w : Witness L F E U N) (claim : ∀ U X, Higher L F (pair U X) ↔ Claim E U X) :
    Verified E U N X ↔ Exact (fun z => ¬ F z) (block U) X := by
  obtain ⟨Y, z, y, d, t⟩ := w m
  have p : Mem Y (words (block U)) := (mem_words_iff (block_small u)).2 fun _ h => ((y _).1 h).1
  have bound (W a) (j : Mem a N) (v : Output E U W a) :
      Lex (block U) (bit true W) (bit true Y) := by
    have g := ((claim _ _).2 ⟨a, Cut.of_mem n j, v⟩).2.2
    rw [fst_pair, snd_pair] at g
    exact (g U m (fun _ r => r)).right (maximum_agree y (fun _ r => r)).flip
  constructor
  · rintro ⟨_, _, h, ⟨a, s, r⟩, v⟩
    have eq := (bound _ _ s r).antisymm (block_inclusion u) (v _ p _ d t)
    have b := (mem_words_iff (block_small u)).1 h
    have i : X = Y := by
      apply obj_ext
      intro x
      exact ⟨fun g => (eq x (b _ g)).1 g, fun g => (eq x ((y _).1 g).1).2 g⟩
    exact i.symm ▸ y
  · intro e
    obtain rfl := e.unique y
    exact ⟨u, n, p, ⟨z, d, t⟩, fun W _ a j => bound W a j⟩

end OrdinalRecursion.Splitting.Friedman.Levels
