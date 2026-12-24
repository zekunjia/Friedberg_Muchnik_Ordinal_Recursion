module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelMatrix
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelFamilies

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {L G K V R S T U P Q X Z : Obj height.{u}} {Γ : Type (u+1)}
  {v : Scope Γ (Obj height.{u})} {p : Γ → Obj height}
  {F : Obj height.{u} → Prop}

def Unbounded (L : Obj height.{u}) := ∀ U, Mem U rows → ∃ K, Mem K L ∧ Included U K

noncomputable def decode (L G P : Obj height.{u}) :=
  Long.select limit (book L) (fun e => ∃ z, Mem z P ∧ Match L G z e)

theorem mem_decode : Mem X (decode L G P) ↔ Mem X (book L) ∧ ∃ z, Mem z P ∧ Match L G z X :=
  Long.mem_select limit _ ((Term.param P).simple.bex
    (bounded_match L G Term.last.simple (Term.coord 0).lift.simple))

theorem simple_decode (L G : Obj height.{u}) (a : Simple v p) :
    Simple v (fun w => decode L G (p w)) :=
  Long.simple_select limit (P := fun w e => ∃ z, Mem z (p w) ∧ Match L G z e)
    (Term.param (book L)).simple (a.lift.bex
      (bounded_match L G Term.last.simple Term.last.lift.simple))

theorem decode_valid (G : Obj height.{u}) (c : Unbounded L) (a : Valid P) :
    ∃ U, ValidList L (decode L G P) U := by
  obtain ⟨U, m, p⟩ := a
  obtain ⟨J, n, j⟩ := c U m
  refine ⟨J, n, fun e u => ?_⟩
  obtain ⟨b, z, x, d, _⟩ := mem_decode.mp u
  obtain ⟨r, s, rfl, g, _⟩ := productObj_iff.mp (p _ x)
  have t := d.width
  rw [fst_pair] at t
  refine ⟨?_, ?_, included_trans t (fun _ y =>
    j _ (((ZFSet.isOrdinal_toZFSet alpha).mem m).isTransitive.mem_trans y g))⟩
  · obtain ⟨_, _, rfl, h, _⟩ := productObj_iff.mp b
    rwa [fst_pair]
  · obtain ⟨i, y, rfl, _, f⟩ := productObj_iff.mp b
    obtain ⟨w, t, rfl, _, h⟩ := productObj_iff.mp f
    rwa [date, snd_pair, snd_pair]

theorem decode_result (c : Unbounded L) :
    Success (test L G F) P ↔ Valid P ∧ Pass L F (decode L G P) := by
  refine and_congr_right fun a => ?_
  constructor
  · intro n
    refine ⟨decode_valid _ c a, fun e m k b u => ?_⟩
    obtain ⟨d, z, w, g⟩ := mem_decode.mp m
    obtain ⟨U, h, p⟩ := a
    have v := incl_prod (show Included U rows from fun _ y => Cut.of_mem h y)
      (fun _ y => y) z (p z w)
    exact Classical.byContradiction fun no => n z w ⟨v, e, d, g, k, b, u, no⟩
  · rintro a z w ⟨_, e, d, g, k, b, u, no⟩
    exact no (a.2 e (mem_decode.mpr ⟨d, z, w, g⟩) k b u)

def Decodes (L G P Q : Obj height.{u}) := Valid P ∧ Q = decode L G P

theorem decodes_strict (L G : Obj height.{u}) : StrictGraph Mem (Decodes L G) :=
  (SigmaOne.matrix ((bounded_valid (Term.coord 0).simple).conj
    ((Term.coord 1).simple.eq (simple_decode L G (Term.coord 0).simple)))).strict

theorem decodes_result (c : Unbounded L) :
    Success (test L G F) P ↔ ∃ Q, Decodes L G P Q ∧ Pass L F Q := by
  rw [decode_result c]
  exact ⟨fun v => ⟨_, ⟨v.1, rfl⟩, v.2⟩, fun ⟨_, ⟨a, e⟩, b⟩ => ⟨a, e ▸ b⟩⟩

theorem test_dichotomy (l : Included L rows) (c : Unbounded L) (G : Obj height.{u}) (f : Matrix F) :
    FamilyDichotomy (Success (test L G F)) :=
  (pass_dichotomy l f).pullback limit (decodes_strict L G)
    (fun _ _ _ a b => a.2.trans b.2.symm) (fun _ => decodes_result c)

noncomputable def row (R : Obj height.{u}) := productObj ((ops limit).singleton R) time

theorem row_valid (r : Mem R rows) : Valid (row R) := by
  have t : Mem (Scale.step R) rows := by
    obtain ⟨i, h, rfl⟩ := (cut_iff limit proper.le _).mp r
    rw [Scale.step_point]
    exact (cut_point limit _).mpr (alpha_limit.succ_lt h)
  refine ⟨_, t, incl_prod ?_ (fun _ m => m)⟩
  intro x m
  obtain rfl := ((ops limit).singleton_spec _ _).mp m
  exact (Scale.step_eq.mpr rfl).1

theorem row_close (a : Code L G R K V) : Close V K (decode L G (row R)) := by
  intro s m
  have t := next_in_time m
  obtain ⟨x, y, e, b, w⟩ := productObj_iff.mp a.1
  obtain ⟨rfl, rfl⟩ := pair_eq.mp e
  refine ⟨triple K V (Scale.step s), mem_decode.mpr ⟨productObj_iff.mpr
    ⟨_, _, rfl, b, productObj_iff.mpr ⟨_, _, rfl, w, t⟩⟩, pair R s,
    productObj_iff.mpr ⟨_, _, rfl, ((ops limit).singleton_spec _ _).mpr rfl, m⟩, ?_⟩, ?_⟩
  · simp only [Match, word, date, triple, fst_pair, snd_pair]
    exact ⟨a, Scale.step_eq.mpr rfl⟩
  · simp only [word, date, triple, fst_pair, snd_pair]
    exact ⟨fun _ y => y, (Scale.step_eq.mpr rfl).2.1, fun _ _ => Iff.rfl⟩

theorem row_success (g : InjectionTable (alphabet L) rows G) (r : Mem R rows)
    (a : Code L G R K V) (x : Exact (fun z => ¬ F z) (block K) V) :
    Success (test L G F) (row R) := by
  refine ⟨row_valid r, ?_⟩
  rintro z m ⟨_, e, d, ⟨v, t⟩, k, _, i, no⟩
  obtain ⟨u, s, rfl, l, h⟩ := productObj_iff.mp m
  obtain rfl := ((ops limit).singleton_spec _ _).mp l
  rw [fst_pair] at v
  rw [snd_pair] at t
  obtain ⟨b, w⟩ := v.unique g a
  rw [b] at i
  rw [w] at no
  have q := next_in_time h
  rw [Scale.step_eq.mp t] at q
  exact no (.inl (maximum_agree x (incl_prod i (time_inclusion q))))

end OrdinalRecursion.Splitting.Friedman.Levels
