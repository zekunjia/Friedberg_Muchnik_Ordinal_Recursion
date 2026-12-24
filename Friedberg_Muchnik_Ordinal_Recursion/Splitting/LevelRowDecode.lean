module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelRowEncode

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels.SingleLevel

open Ordinal Order High Eval

universe u

variable {L G K V R D S T U W X Y Z P Q e : Obj height.{u}}
  {Γ : Type (u+1)} {v : Scope Γ (Obj height.{u})} {r k w x b z : Γ → Obj height}
  {F : Obj height.{u} → Prop}

theorem lex_clip (k : Mem K rows) (d : Mem T time) {B : Obj height.{u} → Prop} :
    Lex (block K) (bit true (meet V (productObj K T))) B ↔ Lex (productObj K T) (bit true V) B := by
  have e : Agree (productObj K T) (bit true (meet V (productObj K T))) (bit true V) :=
    fun _ a => mem_meet.trans (and_iff_left a)
  have i := initial_product (k := K) d (time_inclusion d)
  constructor
  · exact fun g => (g.truncate (block_inclusion k) i).left e.flip
  intro p
  have m := p.left e
  by_cases g : Agree (productObj K T) (bit true (meet V (productObj K T))) B
  · exact lex_of_included fun z _ a => (g z (mem_meet.mp a).2).mp a
  exact m.extend i g

noncomputable def entry (z e : Obj height.{u}) :=
  pair (fst e) (meet (snd e) (productObj (fst e) (through (snd z))))

def Reads (z e y : Obj height.{u}) := RowCode (fst z) (fst e) (snd e) ∧ y = entry z e

theorem bounded_reads (a : Simple v z) (p : Simple v k) (b : Simple v x) :
    Bounded Mem v (fun w => Reads (z w) (k w) (x w)) := by
  have d := Long.simple_product (simple_fst p) (simple_through (simple_snd a))
  exact (bounded_row_code (simple_fst a) (simple_fst p) (simple_snd p)).conj
    (b.eq (simple_pair (simple_fst p) ((simple_snd p).meet d)))

noncomputable def decode (L P : Obj height.{u}) :=
  Long.select limit (alphabet L) (fun y =>
    ∃ z, Mem z P ∧ ∃ e, Mem e (alphabet L) ∧ Reads z e y)

theorem mem_decode : Mem Y (decode L P) ↔ Mem Y (alphabet L) ∧
    ∃ z, Mem z P ∧ ∃ e, Mem e (alphabet L) ∧ Reads z e Y :=
  Long.mem_select limit _ ((Term.param P).simple.bex ((Term.param (alphabet L)).simple.bex
    (bounded_reads Term.last.lift.simple Term.last.simple (Term.coord 0).lift.lift.simple)))

theorem simple_decode (L : Obj height.{u}) (a : Simple v x) :
    Simple v (fun w => decode L (x w)) :=
  Long.simple_select limit (P := fun w y =>
    ∃ z, Mem z (x w) ∧ ∃ e, Mem e (alphabet L) ∧ Reads z e y)
    (Term.param (alphabet L)).simple (a.lift.bex ((Term.param (alphabet L)).simple.bex
      (bounded_reads Term.last.lift.simple Term.last.simple Term.last.lift.lift.simple)))

theorem entry_word (c : RowCode (fst Z) (fst e) (snd e)) :
    Included (snd (entry Z e)) (block (fst e)) := by
  rw [entry, snd_pair]
  exact fun _ a => (mem_words.mp c.2.1).2 _ (mem_meet.mp a).1

theorem entry_allowed (a : Mem e (alphabet L)) (c : RowCode (fst Z) (fst e) (snd e)) :
    Mem (entry Z e) (alphabet L) := by
  have k : Mem (fst e) L := by
    obtain ⟨i, _, rfl, b, _⟩ := productObj_iff.mp a
    rwa [fst_pair]
  have w := (mem_words.mp ((mem_words_iff (block_small c.1)).mpr (entry_word c))).1
  rw [entry, snd_pair] at w
  exact productObj_iff.mpr ⟨fst e, _, rfl, k, w⟩

theorem decode_domain (L : Obj height.{u}) (d : Valid P) : ListDomain L (decode L P) := by
  obtain ⟨U, u, g⟩ := d
  refine ⟨U, u, fun y a => ?_⟩
  obtain ⟨_, z, m, e, t, c, rfl⟩ := mem_decode.mp a
  have k : Mem (fst e) L := by
    obtain ⟨i, _, rfl, b, _⟩ := productObj_iff.mp t
    rwa [fst_pair]
  obtain ⟨r, s, rfl, b, _⟩ := productObj_iff.mp (g _ m)
  have j := entry_word c
  rw [fst_pair] at c
  simp only [EntryAtMost, entry, fst_pair, snd_pair] at j ⊢
  exact ⟨trivial, k, c.within u b, j⟩

theorem entry_lex (k : Mem (fst e) rows) (d : Mem (snd Z) time) :
    Lex (block (fst (entry Z e))) (bit true (snd (entry Z e))) (fun i => ¬ F i) ↔
      Lex (productObj (fst e) (through (snd Z))) (bit true (snd e)) (fun i => ¬ F i) := by
  rw [entry, fst_pair, snd_pair, through_eq d]
  exact lex_clip k (next_in_time d)

theorem decode_result :
    Success (rejects L F) P ↔ Valid P ∧ Lists L F (decode L P) := by
  refine and_congr_right fun p => ?_
  have md (z) (m : Mem z P) : Mem z (block rows) := by
    obtain ⟨U, u, g⟩ := p
    exact block_inclusion u _ (g z m)
  have mt (z) (m : Mem z P) : Mem (snd z) time := by
    obtain ⟨_, _, rfl, _, d⟩ := productObj_iff.mp (md z m)
    rwa [snd_pair]
  constructor
  · intro q
    refine ⟨decode_domain L p, fun y a => ?_⟩
    obtain ⟨_, z, m, e, t, c, rfl⟩ := mem_decode.mp a
    exact (entry_lex c.1 (mt z m)).mpr (Classical.byContradiction fun b =>
      q z m ⟨md z m, e, t, c, b⟩)
  · rintro q z m ⟨_, e, t, c, b⟩
    have a := mem_decode.mpr ⟨entry_allowed t c, z, m, e, t, c, rfl⟩
    exact b ((entry_lex c.1 (mt z m)).mp (q.2 _ a))

theorem decode_offers : Offers (Success (rejects L F)) (Lists L F) := by
  refine ⟨fun P Q => Valid P ∧ Q = decode L P,
    (SigmaOne.matrix ((bounded_valid (Term.coord 0).simple).conj
      ((Term.coord 1).simple.eq (simple_decode L (Term.coord 0).simple)))).strict, fun P => ?_⟩
  rw [decode_result]
  exact ⟨fun v => ⟨_, ⟨v.1, rfl⟩, v.2⟩, fun ⟨_, ⟨a, e⟩, b⟩ => ⟨a, e ▸ b⟩⟩

/-- For any set of allowed widths, including bounded and empty sets, the
single-level comparison matrix and the list test reduce to each other. -/
theorem matrix_lists (l : Included L rows) (f : Matrix F) :
    Matrix (rejects L F) ∧ Equivalent (Success (rejects L F)) (Lists L F) :=
  ⟨rejects_matrix L f, decode_offers, encode_offers l⟩

end OrdinalRecursion.Splitting.Friedman.Levels.SingleLevel
