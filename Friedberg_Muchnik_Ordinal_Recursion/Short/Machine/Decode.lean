module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Machine.Actions

@[expose] public section

namespace OrdinalRecursion.Short.Machine
open Order Ordinal Schedule Addresses Single High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

variable {h l} {B : Base h l} (D : Machine B)

variable {n m t b a : StrictCofinalityIndex β} {u U V : Obj β}

theorem after (v : B.Primary n) (e : next h n = m) : ¬B.Primary m := by
  intro p
  obtain ⟨a, q, s, w⟩ := v
  have eq := w.reserve_eq.symm.trans e
  obtain ⟨x, _, _, g⟩ := w.2
  have o := ((B.primary_iff _).1 p).1.2
  rw [← eq, g, right_at, stageClock, second_pair] at o
  exact zero_ne_one h o.symm

theorem tags (t : StrictCofinalityIndex β) : smallKey (D.info t) = D.key t ∧
    marker (D.info t) = D.bound t ∧ (visiting (D.info t) = oneObj h ↔ B.Primary t) ∧
    (Hit h (D.info t) ↔ ∃ n, D.Follows t n) := by
  have sep : ∀ n, D.Follows t n → visiting (D.info t) = zeroObj h := fun _ f => f.read.1
  by_cases p : B.Primary t
  · obtain ⟨b, u, q⟩ := D.primary p
    obtain ⟨_, e, _⟩ := q.fields
    have s : ¬∃ n, D.Follows t n := by
      rintro ⟨n, a⟩
      exact zero_ne_one h ((sep n a).symm.trans q.read.1)
    have g : ¬ Hit h (D.info t) := fun z => zero_ne_one h (z.1.symm.trans q.read.1)
    simp only [p, s, g, q.read.1, iff_self, and_true]
    rw [D.info_eq t, e]
    fm_data
    trivial
  rcases D.secondary p with ⟨_, e⟩ | ⟨n, f⟩
  · have s : ¬Hit h (D.info t) := by
      rw [D.info_eq t, datum_blank e]
      unfold Hit
      fm_data
      exact fun g => zero_ne_one h g.2
    have z : ¬∃ n, D.Follows t n := fun ⟨_, f⟩ => s ⟨f.read.1, f.read.2.1⟩
    have y := datum_blank e
    simp only [s, z, p, iff_self, and_true]
    rw [D.info_eq t, y]
    fm_data
    simp [zero_ne_one h]
  · have g : Hit h (D.info t) := ⟨f.read.1, f.read.2.1⟩
    have z : ∃ n, D.Follows t n := ⟨_, f⟩
    simp only [g, z, p, iff_self, and_true]
    rw [D.info_eq t, f.2.datum]
    fm_data
    simp [zero_ne_one h]

theorem seen (t a : StrictCofinalityIndex β) :
    visiting (D.info t) = oneObj h ∧ label (D.info t) = obj h a ↔ B.Seen a t := by
  rw [(D.tags t).2.2.1, B.seen_iff]
  apply and_congr_right
  intro p
  obtain ⟨b, u, c⟩ := D.primary p
  rw [c.read.2.1, obj_eq]

theorem follows_iff (m n : StrictCofinalityIndex β) : D.Follows m n ↔ next h n = m ∧
    B.Primary n ∧ sending (D.info n) = oneObj h ∧ D.responseAt n = zeroObj h := by
  constructor
  · intro f
    have a := f.1.2
    rw [D.cell_eq f.before, (D.tags n).2.2.1, D.no_row] at a
    exact ⟨f.next_eq, a⟩
  · rintro ⟨e, p, s, y⟩
    rcases D.secondary (after p e) with ⟨z, _⟩ | ⟨u, f⟩
    · have q := (successor_at h n m).2 e.symm
      exfalso
      refine z ⟨_, q.1, q, ?_⟩
      rw [D.cell_eq ((obj_mem h n m).1 q.1), (D.tags n).2.2.1, D.no_row]
      exact ⟨p, s, y⟩
    · rwa [next_injective h (f.next_eq.trans e.symm)] at f

def Finish (a b m : StrictCofinalityIndex β) (U V : Obj β) :=
  ∃ n, D.Follows m n ∧ who n = a ∧ birth (D.info n) = obj h b ∧ B.pos n = U ∧ B.neg n = V

noncomputable def run : Run β where
  ledger := ⟨Cut (projectum β), oneObj h,
    fun i t x => side (D.info t) = boolObj h i ∧ Mem x (D.responseAt t)⟩
  marker := D.mark
  finish := D.Finish

theorem finish_hit (a m : StrictCofinalityIndex β) :
    (∃ b U V, D.run.finish a b m U V) ↔ Hit h (D.info m) ∧ label (D.info m) = obj h a := by
  constructor
  · rintro ⟨_, _, _, n, f, rfl, _⟩
    exact ⟨⟨f.read.1, f.read.2.1⟩, f.read.2.2.1⟩
  · rintro ⟨g, e⟩
    obtain ⟨n, f⟩ := (D.tags m).2.2.2.mp g
    obtain ⟨b, u, c⟩ := D.primary ((D.follows_iff _ _).1 f).2.1
    exact ⟨b, _, _, n, f, (obj_eq h _ _).1 (f.read.2.2.1.symm.trans e), c.read.2.2.2.1, rfl, rfl⟩

theorem finish_unique {x c : StrictCofinalityIndex β} {W Z : Obj β}
    (a₁ : D.run.finish a b m U V) (a₂ : D.run.finish x c m W Z) : a = x := by
  obtain ⟨n, p, rfl, _⟩ := a₁
  obtain ⟨t, q, rfl, _⟩ := a₂
  rw [next_injective h (p.next_eq.trans q.next_eq.symm)]

end OrdinalRecursion.Short.Machine
