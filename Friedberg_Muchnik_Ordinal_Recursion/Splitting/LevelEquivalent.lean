module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelDecode
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanRealization

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {L G P Q : Obj height.{u}} {F A B D : Obj height.{u} → Prop}

/-- A true list can be answered using all the times of a single row. -/
theorem test_offers (l : Included L rows) (c : Unbounded L)
    (g : InjectionTable (alphabet L) rows G) (f : Matrix F) :
    Equivalent (Success (test L G F)) (Pass L F) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  refine ⟨⟨_, decodes_strict L G, fun _ => decodes_result c⟩,
    fun P Q => ∃ U, Decodes L G Q U ∧ Forward L P U,
    (((decodes_strict L G).apply (Term.coord 1).lift .last).conj
      ((forward_strict L).apply (Term.coord 0).lift .last)).ex, ?_⟩
  intro P
  constructor
  · intro p
    obtain ⟨K, a⟩ := p.1
    have k := l _ a.1
    obtain ⟨X, x⟩ := f.maximum k
    have m : Mem X (space limit proper) :=
      subset_small (block_small k) X.property (fun _ b => ((x (objOfMem (y := X) b)).1 b).1)
    obtain ⟨R, r, e⟩ := code_exists l g a.1 m
    exact ⟨row R, ⟨_, ⟨row_valid r, rfl⟩, forward_of_close a p x (row_close e)⟩,
      row_success g r e x⟩
  · rintro ⟨Q, ⟨_, ⟨_, rfl⟩, y⟩, a⟩
    exact y.sound l ((decode_result c).1 a).2

def SliceQuestion (D : Obj height.{u} → Prop) (P Q : Obj height) :=
  ValidTags limit P ∧ positive D (slice (zeroObj limit) P) ∧ Q = slice (oneObj limit) P

theorem slice_strict (m : Native1 Mem (fun x => ¬ D x)) : StrictGraph Mem (SliceQuestion D) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have p := (@Term.coord (Obj height.{u}) 2 0).simple
  have q := (@Term.coord (Obj height.{u}) 2 1).simple
  have a := Term.last.simple.eq (simple_slice (zeroObj limit) p.lift)
  have s := ((SigmaOne.matrix a).strict.conj ((strict_positive m).apply .last)).ex
  refine ((SigmaOne.matrix (bounded_validTags limit p)).strict.conj
    (s.conj (SigmaOne.matrix (q.eq (simple_slice (oneObj limit) p))).strict)).congr ?_
  intro w
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun ⟨_, e, y⟩ => e ▸ y, fun y => ⟨_, rfl, y⟩⟩

theorem slice_result :
    positive (join limit D B) P ↔ ∃ Q, SliceQuestion D P Q ∧ positive B Q := by
  rw [positive_join_iff]
  exact ⟨fun ⟨a, b, u⟩ => ⟨_, ⟨a, b, rfl⟩, u⟩, fun ⟨_, ⟨a, b, e⟩, u⟩ => ⟨a, b, e ▸ u⟩⟩

theorem slice_offers (B : Obj height.{u} → Prop) (m : Native1 Mem (fun x => ¬ D x)) :
    Equivalent (positive (join limit D B)) (positive B) := by
  refine ⟨⟨_, slice_strict m, fun _ => slice_result⟩, fun P Q => Q = tagSupport (oneObj limit) P,
    (SigmaOne.matrix ((Term.coord 1).simple.eq
      (simple_tagSupport (oneObj limit) (Term.coord 0).simple))).strict, ?_⟩
  intro P
  constructor
  · intro a
    refine ⟨_, rfl, fun x r => ?_⟩
    obtain ⟨y, h, rfl⟩ := mem_tagSupport.mp r
    exact (join_one limit y).mpr (a _ h)
  · rintro ⟨_, rfl, b⟩ x e
    exact (join_one limit x).mp (b _ (mem_tagSupport.mpr ⟨x, e, rfl⟩))

theorem single_translation (m : Native1 Mem (fun x => ¬ D x)) (f : Matrix F) :
    ∃ Y, Native1 Mem Y ∧ Equivalent (positive (join limit D Y)) (Success F) ∧
      ∃ R, StrictGraph Mem R ∧ (∀ x y z, R x y → R x z → y = z) ∧
        (∀ x y, R x y → Valid y) ∧
        ∀ P, positive (join limit D Y) P ↔ ∃ Q, R P Q ∧ Success F Q := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  obtain ⟨Y, n, _, S, T, s, t, _, _, i, v, u, w⟩ := f.translations
  refine ⟨Y, n, (slice_offers Y m).trans limit ⟨⟨T, t, w⟩, S, s, u⟩,
    fun x y => ∃ z, SliceQuestion D x z ∧ T z y,
    (((slice_strict m).apply (Term.coord 0).lift .last).conj
      (t.apply .last (Term.coord 1).lift)).ex, ?_, ?_, ?_⟩
  · rintro x y z ⟨_, ⟨_, _, rfl⟩, a⟩ ⟨_, ⟨_, _, rfl⟩, b⟩
    exact i _ _ _ a b
  · rintro x y ⟨z, _, a⟩
    exact v _ _ a
  · intro P
    rw [slice_result]
    constructor
    · rintro ⟨z, a, b⟩
      obtain ⟨Q, y, g⟩ := (w z).1 b
      exact ⟨Q, ⟨z, a, y⟩, g⟩
    · rintro ⟨Q, ⟨z, a, y⟩, g⟩
      exact ⟨z, a, (w z).2 ⟨Q, y, g⟩⟩

end OrdinalRecursion.Splitting.Friedman.Levels
