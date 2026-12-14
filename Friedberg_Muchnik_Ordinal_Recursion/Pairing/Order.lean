module

public import Mathlib.SetTheory.Ordinal.Arithmetic

namespace OrdinalRecursion.Pairing

@[expose] public section

open Ordinal Order

universe u

variable {a b x y i j : Ordinal.{u}}

noncomputable def key (p : Ordinal.{u} × Ordinal.{u}) :
    Ordinal.{u} ×ₗ Ordinal.{u} ×ₗ Ordinal.{u} :=
  toLex (max p.1 p.2, toLex p)

theorem key_injective : Function.Injective (@key.{u}) :=
  fun _ _ h => congrArg Prod.snd h

def Earlier (p q : Ordinal.{u} × Ordinal.{u}) : Prop := key p < key q

instance : IsWellOrder _ (@Earlier.{u}) := key_injective.isWellOrder _

theorem earlier_iff : Earlier (a, b) (x, y) ↔
    max a b < max x y ∨ (max a b = max x y ∧ (a < x ∨ (a = x ∧ b < y))) := by
  simp only [Earlier, key, Prod.Lex.lt_iff, ofLex_toLex]

theorem earlier_max_le (h : Earlier (a, b) (x, y)) : max a b ≤ max x y :=
  (earlier_iff.mp h).elim le_of_lt (fun he => he.1.le)

theorem position_card (a b : Ordinal.{u}) :
    (typein Earlier (a, b)).card ≤
    Cardinal.lift.{u + 1} ((succ (max a b)).card * (succ (max a b)).card) := by
  let m := succ (max a b)
  let D := {p : Ordinal.{u} × Ordinal.{u} // Earlier p (a, b)}
  have hm (p : D) : max p.val.1 p.val.2 < m :=
    (earlier_max_le p.property).trans_lt (lt_succ _)
  let f (p : D) : Set.Iio m × Set.Iio m :=
    (⟨_, (le_max_left _ _).trans_lt (hm p)⟩, ⟨_, (le_max_right _ _).trans_lt (hm p)⟩)
  have hi : Function.Injective f := by
    intro p q h
    exact Subtype.ext (congrArg (fun z : Set.Iio m × Set.Iio m => (z.1.val, z.2.val)) h)
  rw [card_typein, Cardinal.lift_mul, ← cardinalMk_Iio, Cardinal.mul_def]
  exact Cardinal.mk_le_of_injective hi

noncomputable def code (a b : Ordinal.{u}) : Ordinal.{u} :=
  (mem_range_lift_of_card_le (position_card a b)).choose

theorem lift_code (a b : Ordinal.{u}) : lift.{u + 1} (code a b) = typein Earlier (a, b) :=
  (mem_range_lift_of_card_le (position_card a b)).choose_spec

theorem code_lt_iff : code a b < code x y ↔
    max a b < max x y ∨ (max a b = max x y ∧ (a < x ∨ (a = x ∧ b < y))) := by
  rw [← lift_lt.{u + 1}, lift_code, lift_code, typein_lt_typein, earlier_iff]

theorem code_inj : code a b = code x y ↔ a = x ∧ b = y := by
  rw [← lift_inj.{u + 1}, lift_code, lift_code, typein_inj, Prod.mk.injEq]

theorem max_mono (h : code a b ≤ code x y) : max a b ≤ max x y :=
  le_of_not_gt fun t => h.not_gt (code_lt_iff.mpr (Or.inl t))

theorem max_le (a b : Ordinal.{u}) : max a b ≤ code a b := by
  suffices ∀ m : Ordinal.{u}, ∀ x y, max x y = m → m ≤ code x y from this _ a b rfl
  intro m
  induction m using WellFoundedLT.induction with
  | ind m ih =>
    intro x y he
    apply le_of_not_gt
    intro hlt
    let p := code x y
    have hp : p ≤ code p p := ih p hlt p p (max_self p)
    refine hp.not_gt (code_lt_iff.mpr (Or.inl ?_))
    rw [max_self, he]
    exact hlt

theorem left_le (a b : Ordinal.{u}) : a ≤ code a b :=
  (le_max_left _ _).trans (max_le a b)

theorem right_le (a b : Ordinal.{u}) : b ≤ code a b :=
  (le_max_right _ _).trans (max_le a b)

theorem code_strictMono_left (b : Ordinal.{u}) : StrictMono (fun a => code a b) := by
  intro a x h
  apply code_lt_iff.mpr
  rcases (show max a b ≤ max x b from max_le_max_right b h.le).lt_or_eq with ht | he
  · exact Or.inl ht
  · exact Or.inr ⟨he, Or.inl h⟩

theorem code_strictMono_right (a : Ordinal.{u}) : StrictMono (code a) := by
  intro b y h
  apply code_lt_iff.mpr
  rcases (show max a b ≤ max a y from max_le_max_left a h.le).lt_or_eq with ht | he
  · exact Or.inl ht
  · exact Or.inr ⟨he, Or.inr ⟨rfl, h⟩⟩

theorem exists_pair (i : Ordinal.{u}) : ∃ p : Ordinal.{u} × Ordinal.{u}, code p.1 p.2 = i := by
  have he : lift.{u + 1} i ≤ typein Earlier (i, i) := by
    rw [← lift_code, lift_le]
    exact left_le i i
  obtain ⟨p, hp⟩ := typein_surj Earlier (he.trans_lt (typein_lt_type Earlier (i, i)))
  exact ⟨p, lift_inj.{u + 1}.mp ((lift_code p.1 p.2).trans hp)⟩

noncomputable def unpair (i : Ordinal.{u}) : Ordinal.{u} × Ordinal.{u} := (exists_pair i).choose

@[simp] theorem code_unpair (i : Ordinal.{u}) : code (unpair i).1 (unpair i).2 = i :=
  (exists_pair i).choose_spec

@[simp] theorem unpair_code (a b : Ordinal.{u}) : unpair (code a b) = (a, b) := by
  have h := code_inj.mp (code_unpair (code a b))
  exact Prod.ext h.1 h.2

theorem unpair_injective : Function.Injective (@unpair.{u}) := by
  intro i j h
  exact (code_unpair i).symm.trans ((congrArg (fun p => code p.1 p.2) h).trans (code_unpair j))

theorem max_unpair_le (i : Ordinal.{u}) : max (unpair i).1 (unpair i).2 ≤ i :=
  (max_le _ _).trans_eq (code_unpair i)

theorem fst_le (i : Ordinal.{u}) : (unpair i).1 ≤ i := (le_max_left _ _).trans (max_unpair_le i)

theorem snd_le (i : Ordinal.{u}) : (unpair i).2 ≤ i := (le_max_right _ _).trans (max_unpair_le i)

theorem max_unpair_mono (h : i ≤ j) :
    max (unpair i).1 (unpair i).2 ≤ max (unpair j).1 (unpair j).2 :=
  max_mono (by rwa [code_unpair, code_unpair])

theorem code_lt_omega (ha : a < ω) (hb : b < ω) : code a b < ω := by
  have h := position_card a b
  rw [← lift_code, ← lift_card, Cardinal.lift_le] at h
  have he := card_lt_aleph0.mpr (isSuccLimit_omega0.succ_lt (max_lt ha hb))
  exact card_lt_aleph0.mp (h.trans_lt (Cardinal.mul_lt_aleph0 he he))

end

end OrdinalRecursion.Pairing
