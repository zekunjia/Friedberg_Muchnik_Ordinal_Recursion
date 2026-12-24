module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelPrograms
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelNoTail
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelUnions

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {L M U K P Q X V T : Obj height.{u}}
  {R : Obj height.{u} → Obj height → Prop} {F S : Obj height.{u} → Prop}

def OmitEarly (K X Q V : Obj height.{u}) :=
  ∀ e, Mem e Q → (Mem (fst e) K → Lex (block (fst e)) (bit true (snd e)) (bit true X)) ∧
    (¬ Mem (fst e) K → Mem e V)

def Truncate (L K X T : Obj height.{u}) (R : Obj height → Obj height → Prop) (P V : Obj height) :=
  ∃ k Q, RowAt T k k ∧ R (pair k P) Q ∧ ListDomain L Q ∧ OmitEarly K X Q V

theorem truncate_strict (L K X T : Obj height.{u}) (r : Catalog R) :
    StrictGraph Mem (Truncate L K X T R) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  let d := coords (α := Obj height.{u}) 2
  have c := @Term.coord (Obj height.{u}) 2
  have k := (Term.last (v := d)).lift
  have q := Term.last (v := Bind d)
  have e := (Term.last (v := Bind (Bind d))).simple
  have m := (simple_fst e).mem (Term.param K).simple
  have a := m.implies (bounded_lex true (simple_block (simple_fst e)) (simple_snd e)
    (Term.param X).simple)
  have b := m.neg.implies (e.mem (c 1).lift.lift.lift.simple)
  have t := (bounded_domain L q.simple).conj (q.simple.ball (a.conj b))
  have y := r.strict.on_simple (k.simple_pair (c 0).lift.lift) q.simple
  exact ((SigmaOne.matrix (Bounded.rowAt (.param T) k k)).strict.conj
    (y.conj (SigmaOne.matrix t).strict)).ex.ex

theorem truncate_sound (k : Cut alpha K) (x : Exact (fun z => ¬ F z) (block K) X)
    (t : ∀ j, RowAt T j j ↔ Mem j K ∧ Reliable L S F R j)
    (a : Truncate L K X T R P V) (v : Lists L F V) : Success S P := by
  obtain ⟨j, Q, m, r, q, e⟩ := a
  refine ((t _).1 m).2 P Q r ⟨q, fun u d => ?_⟩
  by_cases b : Mem (fst u) K
  · have i : Included (fst u) K := fun _ g =>
      ((ZFSet.isOrdinal_toZFSet alpha).mem k).isTransitive.mem_trans g b
    exact ((e _ d).1 b).right (maximum_agree x (block_incl i))
  exact v.2 _ ((e _ d).2 b)

theorem truncate_tail (l : Included L rows) (k : Cut alpha K)
    (x : Exact (fun z => ¬ F z) (block K) X)
    (a : Lists L F Q) (d : Avoids K U Q) (u : Cut alpha U)
    (o : Mem M U) : ∃ V, OmitEarly K X Q V ∧ Lists L F V ∧ Late M V := by
  obtain ⟨V, m, v⟩ := restrict_list (remove L K) a.1
  have h : Included (remove L K) L := fun _ g => (mem_remove.mp g).1
  refine ⟨V, fun e b => ?_, ⟨domain_mono h m, fun _ g => a.2 _ ((v _).1 g).1⟩, fun e b => ?_⟩
  · constructor
    · intro r
      have i : Included (fst e) K := fun _ g =>
        ((ZFSet.isOrdinal_toZFSet alpha).mem k).isTransitive.mem_trans g r
      exact (a.2 _ b).right (maximum_agree x (block_incl i)).flip
    · intro r
      obtain ⟨_, _, f⟩ := a.1
      exact (v _).2 ⟨b, mem_remove.mpr ⟨(f _ b).2.1, r⟩⟩
  · obtain ⟨y, p⟩ := (v _).1 b
    have n := d _ y (mem_remove.mp p).2
    rcases Tame.compare (δ := alpha) (l _ (h _ p)) u with a|eq|a
    · exact (n a).elim
    · rwa [eq]
    exact ((ZFSet.isOrdinal_toZFSet alpha).mem (l _ (h _ p))).isTransitive.mem_trans o a

theorem gap_above (l : Included L rows) (s : Matrix S) (f : Matrix F)
    (r : Catalog R) (d : ¬ StrictPredicate Mem (Success S)) (k : Cut alpha K) :
    ∃ j, ∃ hj : j < omegaOne, Gap L S F R K (segment hj) := by
  obtain ⟨X, x⟩ := f.maximum k
  obtain ⟨T, t⟩ := sound_indices L s f r k
  by_contra no
  apply d
  refine strict_of_tail l s f (truncate_strict L K X T r)
    (fun _ _ => truncate_sound k x t) ?_
  intro P p M m
  obtain ⟨j, hj, o⟩ := cut_bound m
  by_contra miss
  refine no ⟨j, hj, P, p, fun i b v Q w a h => ?_⟩
  obtain ⟨V, e, y, u⟩ := truncate_tail l k x a h (segment_cut hj) o
  exact miss ⟨V, ⟨i, Q, (t i).2 ⟨b, v⟩, w, a.1, e⟩, y, u⟩

theorem Gap.grow (g : Gap L S F R K U) (i : Included U V) : Gap L S F R K V := by
  obtain ⟨P, p, e⟩ := g
  exact ⟨P, p, fun j a b Q q h d => e _ a b _ q h (fun z m n r => d z m n (i _ r))⟩

theorem gap_obstruction (sub : Included M L) (r : Catalog R)
    (a : ∀ k, Cut alpha k → ∃ K U, Mem k K ∧ Gap L S F R K U ∧
      ∀ e, Mem e M → ¬ Mem e K → ¬ Mem e U) :
    ¬ Offers (Success S) (Lists M F) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  rintro ⟨Y, y, q⟩
  let Z P Q := Y P Q ∧ ListDomain M Q
  have z : StrictGraph Mem Z := SigmaTwo.conj y
    (SigmaOne.matrix (bounded_domain M (Term.coord 1).simple)).strict
  obtain ⟨k, h, b⟩ := r.onto Z z
  have v : Reliable L S F R k := by
    intro P Q w m
    obtain ⟨p, d⟩ := (b _ _).1 w
    exact (q _).2 ⟨Q, p, d, m.2⟩
  obtain ⟨K, U, j, ⟨P, p, t⟩, e⟩ := a _ h
  obtain ⟨Q, m, d⟩ := (q _).1 p
  refine t _ j v Q ((b _ _).2 ⟨m, d.1⟩) ⟨domain_mono ?_ d.1, d.2⟩ ?_
  · exact sub
  · intro w u
    obtain ⟨_, _, f⟩ := d.1
    exact e _ (f _ u).2.1

end OrdinalRecursion.Splitting.Friedman.Levels
