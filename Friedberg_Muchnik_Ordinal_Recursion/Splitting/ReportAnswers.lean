module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ReportSurvival
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Joint

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Report

open High Eval

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d e f : Γ → Obj β}
  {W A U m t x y z : Obj β}

open Decision Schedule Splitting.Priority

variable {h : IsSuccLimit β} {L : Ballot h} {ℓ : Obj β → Obj β} {J : HighDisplay h}
  {H P Q R B Y r j k : Obj β}

namespace Run

variable {W : Obj β} (d : Run h W) {n m₀ u v₀ o : StrictCofinalityIndex β} {b : Obj β} {i : Bool}

variable {Q₀ : Bool → Obj β} {e : Obj β}

theorem decision (p : d.Tables n A B Q₀) (c : d.Good i b) :
    Mem b (d.T n) ↔ Mem b (d.D n) ∧
      Accept d.L W i (obj h n) (d.H n) A (d.D n) (Q₀ i) b := by
  rw [p.votes_eq, mem_votes]
  apply and_congr_right
  intro _
  have z := (d.L.exclusive _ _ c.side).2
  cases i
  · exact or_iff_left (fun a => z a.1)
  · exact or_iff_right (fun a => z a.1)

theorem success (c : d.Good i b) (j : d.J.J (d.L.key b) e) (y : d.Yes b) :
    ∃ U w, ¬ SectionOfCode h e (triple (tagSupport b W) U w) ∧ positive (d.oracle i) U := by
  obtain ⟨n, q⟩ := d.yes.mp y
  obtain ⟨A, B, Q, p⟩ := d.tables n
  obtain ⟨_, _, turn, z, m, rfl, u, k, a, no, f⟩ := (d.decision p c).mp q
  obtain rfl := d.J.list.single _ _ _ j (d.J.sound _ _ _ _ p.stage u)
  have v := mt ((p.blocks i).correct m).mpr no
  obtain ⟨s, g⟩ := not_or.mp v
  exact ⟨mask z, snd (snd (snd z)), s, d.retained c turn q k a (not_not.mp g) f⟩

theorem mask_of_positive (p : positive (d.oracle i) U) : Mask W U := by
  intro x m
  obtain ⟨a, b, rfl, t, _⟩ := p x m
  rw [fst_pair, snd_pair]
  exact ⟨rfl, t⟩

theorem completeness (c : d.Good i b) (j : d.J.J (d.L.key b) e)
    (g : ∃ U w, ¬ SectionOfCode h e (triple (tagSupport b W) U w) ∧ positive (d.oracle i) U) :
    d.Yes b := by
  obtain ⟨U, w, no, a⟩ := g
  by_contra t
  obtain ⟨l, v⟩ := d.listed j
  obtain ⟨m, f⟩ := d.seen b
  obtain ⟨u, k⟩ := d.seen U
  let z := quadruple b e U w
  obtain ⟨r, y⟩ := d.seen z
  let start := max (max l m) (max u r)
  obtain ⟨j, v₁, e, turn⟩ := d.L.cofinal _ c.valid _ (obj_cut h start)
  obtain ⟨n, rfl⟩ := of_cut h v₁
  have g := ((obj_mem h _ _).mp e).le
  obtain ⟨A, B, Q, p⟩ := d.tables n
  have s := v n ((le_max_left ..).trans ((le_max_left ..).trans g)) A p.stage
  have b₀ := f n ((le_max_right ..).trans ((le_max_left ..).trans g))
  have u₀ := k n ((le_max_left ..).trans ((le_max_right ..).trans g))
  have z₀ := y n ((le_max_right ..).trans ((le_max_right ..).trans g))
  have nt : ¬ Mem b (d.T n) := fun a => t (d.yes.mpr ⟨n, a⟩)
  refine nt ((d.decision p c).mpr ⟨b₀, c.side, turn, z, z₀, ?_⟩)
  rw [(p.blocks i).correct z₀]
  simp only [z, quadruple, Blocked, mask, fst_pair, snd_pair]
  exact ⟨trivial, s, u₀, d.mask_of_positive a, not_or.mpr ⟨no, not_not.mpr (d.prior a n)⟩,
    fun _ _ => d.safe c turn a nt⟩

theorem opposite (i : Bool) : OppositeAnswers h W d.Yes (d.oracle i) := by
  intro e
  obtain ⟨b, c, j⟩ := d.good i e
  exact ⟨b, d.success c j, d.completeness c j⟩

end Run
end Report
end OrdinalRecursion.Splitting
