module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelLists

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {L G K V R S T U P Q X Z : Obj height.{u}} {Γ : Type (u+1)}
  {v : Scope Γ (Obj height.{u})} {p t x : Γ → Obj height}
  {F : Obj height.{u} → Prop}

def Higher (L : Obj height.{u}) (F : Obj height → Prop) (z : Obj height) :=
  Mem z (alphabet L) ∧ Upper L F (fst z) (snd z)

theorem higher_pair (l : Included L rows) (x : Exact (fun z => ¬ F z) (block U) X) (m : Mem U L) :
    Higher L F (pair U X) := by
  have a : Mem X (space limit proper) :=
    subset_small (block_small (l _ m)) X.property (fun _ b => ((x (objOfMem (y := X) b)).1 b).1)
  exact ⟨productObj_iff.mpr ⟨_, _, rfl, m, a⟩, by rw [fst_pair, snd_pair]; exact maximum_upper x m⟩

theorem lists_iff_higher (l : Included L rows) (c : Unbounded L) (f : Matrix F) :
    Equivalent (Lists L F) (Higher L F) := by
  have p := (@Term.coord (Obj height.{u}) 2 0).simple
  have q := (@Term.coord (Obj height.{u}) 2 1).simple
  have e := (Term.last (v := coords (α := Obj height.{u}) 2)).simple
  constructor
  · let R := fun P z => ListDomain L P ∧ ∀ r, Mem r P → Included (fst r) (fst z) ∧
      Lex (block (fst r)) (bit true (snd r)) (bit true (snd z))
    have a := (bounded_included (simple_fst e) (simple_fst q.lift)).conj
      (bounded_lex true (simple_block (simple_fst e)) (simple_snd e) (simple_snd q.lift))
    refine ⟨R, (SigmaOne.matrix ((bounded_domain L p).conj (p.ball a))).strict, fun P => ?_⟩
    constructor
    · rintro ⟨⟨K, b, y⟩, w⟩
      obtain ⟨U, m, u⟩ := c _ b
      obtain ⟨X, x⟩ := f.maximum (l _ m)
      refine ⟨_, ⟨⟨K, b, y⟩, fun r d => ?_⟩, higher_pair l x m⟩
      have i := included_trans (y _ d).2.2.1 u
      rw [fst_pair, snd_pair]
      exact ⟨i, (w _ d).right (maximum_agree x (incl_prod i (fun _ a => a))).flip⟩
    · rintro ⟨z, ⟨⟨K, b, y⟩, w⟩, _, _, g⟩
      refine ⟨⟨K, b, y⟩, fun r a => ?_⟩
      have i := (y r a).2.1
      exact (w _ a).2.trans (block_inclusion (l _ i)) (g _ i (w _ a).1)
  · refine ⟨fun z Q => Mem z (alphabet L) ∧ Q = samples L (fst z) (snd z),
      (SigmaOne.matrix ((p.mem (Term.param _).simple).conj
        (q.eq (simple_samples L (simple_fst p) (simple_snd p))))).strict, fun z => ?_⟩
    constructor
    · rintro ⟨m, x⟩
      exact ⟨_, ⟨m, rfl⟩, (upper_iff l x.1).1 x⟩
    · rintro ⟨_, ⟨m, rfl⟩, y⟩
      obtain ⟨U, X, rfl, k, _⟩ := productObj_iff.mp m
      exact ⟨m, (upper_iff l (by rwa [fst_pair])).2 y⟩

noncomputable def dates (L z : Obj height.{u}) :=
  Long.select limit (book L) (fun e => fst e = fst z ∧ word e = snd z)

theorem simple_dates (L : Obj height.{u}) (a : Simple v x) :
    Simple v (fun w => dates L (x w)) :=
  Long.simple_select limit (P := fun w e => fst e = fst (x w) ∧ word e = snd (x w))
    (Term.param _).simple (((simple_fst Term.last.simple).eq (simple_fst a.lift)).conj
      ((simple_word Term.last.simple).eq (simple_snd a.lift)))

theorem mem_dates : Mem P (dates L Z) ↔ Mem P (book L) ∧ fst P = fst Z ∧ word P = snd Z :=
  Long.mem_select limit _ (((simple_fst (Term.coord 0).simple).eq (Term.param (fst Z)).simple).conj
    ((simple_word (Term.coord 0).simple).eq (Term.param (snd Z)).simple))

theorem higher_iff (l : Included L rows) (a : Mem Z (alphabet L)) :
    Higher L F Z ↔ Pass L F (dates L Z) := by
  obtain ⟨K, X, rfl, m, x⟩ := productObj_iff.mp a
  constructor
  · rintro ⟨_, _, y⟩
    simp only [fst_pair, snd_pair] at y
    have d (r) (e : Mem r (dates L (pair K X))) :
        fst r = K ∧ word r = X ∧ Mem (date r) time := by
      obtain ⟨b, i, j⟩ := mem_dates.mp e
      obtain ⟨u, v, rfl, _, w⟩ := productObj_iff.mp b
      obtain ⟨z, s, rfl, _, p⟩ := productObj_iff.mp w
      exact ⟨i.trans (fst_pair _ _), j.trans (snd_pair _ _), by rwa [date, snd_pair, snd_pair]⟩
    refine ⟨⟨K, m, fun r e => ?_⟩, fun r e i b s => ?_⟩
    · obtain ⟨t, _, p⟩ := d _ e
      rw [t]
      exact ⟨m, p, fun _ g => g⟩
    · obtain ⟨t, w, p⟩ := d _ e
      rw [t] at s
      rw [w]
      exact (lex_all (l _ b)).mp (y _ b s) _ p
  · intro y
    refine ⟨a, by rwa [fst_pair], fun i b s => ?_⟩
    rw [fst_pair] at s
    rw [snd_pair, lex_all (l _ b)]
    intro t d
    have r : Mem (triple K X t) (dates L (pair K X)) := by
      refine mem_dates.mpr ⟨productObj_iff.mpr ⟨_, _, rfl, m,
        productObj_iff.mpr ⟨_, _, rfl, x, d⟩⟩, ?_⟩
      simp only [triple, word, fst_pair, snd_pair, and_self]
    have v := y.2 _ r i b
    simp only [triple, date, word, fst_pair, snd_pair] at v
    exact v s

theorem pass_iff_higher (l : Included L rows) (f : Matrix F) :
    Equivalent (Pass L F) (Higher L F) := by
  let _ : Nonempty (Obj height.{u}) := ⟨zeroObj limit⟩
  have p := (@Term.coord (Obj height.{u}) 2 0).simple
  have q := (@Term.coord (Obj height.{u}) 2 1).simple
  constructor
  · refine ⟨fun P z => ∃ Q, Q = dates L z ∧ Forward L P Q,
      ((SigmaOne.matrix (Term.last.simple.eq (simple_dates L q.lift))).strict.conj
        ((forward_strict L).apply (Term.coord 0).lift .last)).ex, fun P => ?_⟩
    constructor
    · intro a
      obtain ⟨K, o⟩ := a.1
      obtain ⟨X, x⟩ := f.maximum (l _ o.1)
      have g := higher_pair l x o.1
      refine ⟨_, ⟨_, rfl, forward_of_close o a x ?_⟩, g⟩
      intro t m
      obtain ⟨k, v, eq, _, n⟩ := productObj_iff.mp g.1
      obtain ⟨rfl, rfl⟩ := pair_eq.mp eq
      refine ⟨triple K X t, mem_dates.mpr ⟨productObj_iff.mpr ⟨_, _, rfl, o.1,
        productObj_iff.mpr ⟨_, _, rfl, n, m⟩⟩, ?_⟩, ?_⟩
      · simp only [triple, word, fst_pair, snd_pair, and_self]
      · simp only [triple, date, word, fst_pair, snd_pair]
        exact ⟨fun _ r => r, fun _ r => r, fun _ _ => Iff.rfl⟩
    · rintro ⟨z, ⟨_, rfl, y⟩, g⟩
      exact y.sound l ((higher_iff l g.1).1 g)
  · refine ⟨fun z Q => Mem z (alphabet L) ∧ Q = dates L z,
      (SigmaOne.matrix ((p.mem (Term.param _).simple).conj (q.eq (simple_dates L p)))).strict, ?_⟩
    intro z
    exact ⟨fun g => ⟨_, ⟨g.1, rfl⟩, (higher_iff l g.1).1 g⟩,
      fun ⟨_, ⟨m, e⟩, a⟩ => (higher_iff l m).2 (e ▸ a)⟩

theorem lists_equivalent (l : Included L rows) (c : Unbounded L) (f : Matrix F) :
    Equivalent (Lists L F) (Pass L F) := by
  have a := pass_iff_higher l f
  exact (lists_iff_higher l c f).trans limit ⟨a.2, a.1⟩

end OrdinalRecursion.Splitting.Friedman.Levels
