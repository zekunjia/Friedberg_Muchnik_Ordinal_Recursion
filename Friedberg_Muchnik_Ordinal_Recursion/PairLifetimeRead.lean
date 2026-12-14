module

public import Friedberg_Muchnik_Ordinal_Recursion.PairLifetimeLaws
public import Friedberg_Muchnik_Ordinal_Recursion.LongMetadata
public import Friedberg_Muchnik_Ordinal_Recursion.LongInitialInput

namespace OrdinalRecursion.Long.Run

@[expose] public section

open Order Ordinal Schedule ZFSet

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d}
  {G : Tick β → Obj β} {y : Block β} {a b : Set.Iio ρ} {r s j m n : Tick β}

namespace Lifetimes

variable (p : R.Lifetimes G) (u : R.Metadata)
include p u

theorem free_iff (v : R.Visit y b n) (w : R.Birth y b n r) :
    t.Free (R.step n) (G n) (blockObj h y) (t.labelObj b) ↔
      ∀ m, m < n → ¬R.Finish y b r m := by
  obtain ⟨hy, hb⟩ := p.visit_span u v le_rfl
  rw [Labels.Free, p.time, p.bound, p.birth_eq w]
  constructor
  · rintro free m lt ⟨q, f, g⟩
    have hit := (p.old_bit u lt hy hb).mpr ⟨r, q, f, g⟩
    apply free _ ((obj_mem h _ _).mpr lt) hit
    rw [p.history _ _ lt, Profile.birth_iff]
    exact ⟨hy, hb, d.span_tick l n (obj_cut h r), g⟩
  · intro no x mx hit recd
    obtain ⟨m, lt, rfl⟩ := (Schedule.within h).mp mx
    obtain ⟨q, f⟩ := (p.bit_iff u).mp ((p.old_bit u lt hy hb).mp hit)
    rw [p.history _ _ lt, Profile.birth_iff] at recd
    exact no _ lt ⟨q, f, recd.2.2.2⟩

variable {E A : Obj β → Obj β → Prop} {T : Ordinal.{u} → Ordinal.{u}}
    {L : Single.LiveMap β} {O : Batch.Omissions β} {P : Single.Instruction β}
    {z : Obj β} {M : Single.Step β} {J : Batch.Responses β}
    {raw : Tick β → Obj β} {mat : Obj β → Obj β → Obj β → Obj β → Obj β → Prop}

theorem oracle_eq (ex : R.Execution E T L O P z A M J mat raw)
    (v : R.Visit y b n) (w : R.Birth y b n r) :
    t.oracle (R.step n) (blockObj h y) (t.labelObj b) = R.input y b r := by
  have le : r ≤ n := by
    rcases (p.birth u _ _ _ _ v).mp w with ⟨_, rfl⟩ | ⟨_, a⟩
    · exact show (0 : Ordinal.{u}) ≤ n.val from zero_le
    · exact a.1
  have col : t.col (R.step n) (obj h r) = R.column r := by
    rcases le.eq_or_lt with rfl | lt
    · exact (ex.column _).symm
    · exact p.toLayout.old_column ex lt
  simp only [Labels.oracle, input, p.birth_eq w, col]

end Lifetimes

end

end OrdinalRecursion.Long.Run
