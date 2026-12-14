module

public import Friedberg_Muchnik_Ordinal_Recursion.Definability.NormalForm
public import Friedberg_Muchnik_Ordinal_Recursion.High.Collection
public import Friedberg_Muchnik_Ordinal_Recursion.HighOrdinal.Objects
import Mathlib.Tactic.FinCases

@[expose] public section

namespace OrdinalRecursion.HighOrdinal

universe u
open Ordinal
open High (fst snd fst_pair snd_pair simple_fst simple_snd simple_matrix)

open Balanced renaming isLimit → limit

variable {β : Ordinal.{u}} [Balanced β]

noncomputable def width (β : Ordinal.{u}) [Balanced β] : Ordinal.{u} → Ordinal.{u} :=
  Classical.choose (strict_cofinal_map (limit (β := β)))

theorem width_spec : StrictMap β (kappa β) (projectum β) (width β) ∧
    ∀ j < projectum β, ∃ i < kappa β, j ≤ width β i :=
  Classical.choose_spec (strict_cofinal_map limit)

theorem block_le : kappa β ≤ sigmaOneCof β := (kappa_spec limit).1.trans Balanced.large

theorem rejection_exists :
    ∃ R : Obj β → Obj β → Prop, Native2 Mem R ∧
      ∀ k v : Obj β, Graph (kappa β) (width β) k v ↔ ∃ y, fst y = v ∧ ¬ R k y := by
  obtain ⟨Q, nq, spec⟩ := width_spec.1.strict.rejection (limit (β := β))
  refine ⟨fun k y => Q k (fst y) (snd y), ?_, fun k v => ?_⟩
  · refine SigmaOne.subst_simple nq (f := fun w : Fin 2 → Obj β => ![w 0, fst (w 1), snd (w 1)]) ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact (Term.coord 0).simple
    · exact simple_fst (Term.coord 1).simple
    · exact simple_snd (Term.coord 1).simple
  · rw [spec]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨Eval.pair v z, fst_pair _ _, ?_⟩
      simpa only [fst_pair, snd_pair] using hz
    · rintro ⟨y, rfl, u⟩
      exact ⟨snd y, u⟩

noncomputable def Reject : Obj β → Obj β → Prop := Classical.choose rejection_exists

theorem reject_spec : Native2 Mem (@Reject β _) ∧
    ∀ k v : Obj β, Graph (kappa β) (width β) k v ↔ ∃ y, fst y = v ∧ ¬ Reject k y :=
  Classical.choose_spec rejection_exists

noncomputable def ErrorCheck : Obj β → Obj β → Obj β → Prop :=
  Classical.choose (reject_spec.1.matrix3 limit)

theorem error_bounded : Matrix3 (@ErrorCheck β _) :=
  (Classical.choose_spec (reject_spec.1.matrix3 limit)).1

theorem reject_iff (k y : Obj β) : Reject k y ↔ ∃ z, ErrorCheck k y z :=
  (Classical.choose_spec (reject_spec.1.matrix3 limit)).2 k y

def Candidate (L k m y : Obj β) : Prop :=
  (∃ w, Mem w L ∧ ProgramCheck m y w) ∧ ∀ z, Mem z L → ¬ ErrorCheck k y z

def Eligible (L k a : Obj β) : Prop :=
  Cut (kappa β) k ∧ ∃ m, Mem m L ∧ ∃ y, Mem y L ∧ Candidate L k m y ∧
    (∀ j, Mem j m → ∀ x, Mem x L → ¬ Candidate L k j x) ∧ ¬ Mem (fst y) a

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {L k m y a : Γ → Obj β}

theorem bounded_candidate (t : Simple v L) (q : Simple v k) (b : Simple v m) (d : Simple v y) :
    Bounded Mem v (fun w => Candidate (L w) (k w) (m w) (y w)) :=
  (t.bex (simple_matrix program_bounded b.lift d.lift Term.last.simple)).conj
    (t.ball (simple_matrix error_bounded q.lift d.lift Term.last.simple).neg)

theorem bounded_eligible (t : Simple v L) (q : Simple v k) (b : Simple v a) :
    Bounded Mem v (fun w => Eligible (L w) (k w) (a w)) := by
  have cut := Bounded.cut limit (block_le.trans (sigmaOneCof_le limit)) (@Term.coord (Obj β) 1 0)
  have h : Bounded Mem v (fun w => Cut (kappa β) (k w)) := by
    refine cut.subst_simple (f := fun w => ![k w]) ?_
    rintro _ ⟨i, rfl⟩
    rw [Subsingleton.elim i 0]
    exact q
  have u := (Term.last (v := v)).simple
  have y := (Term.last (v := Bind v)).simple
  have j := (Term.last (v := Bind (Bind v))).simple
  have g := bounded_candidate t.lift.lift q.lift.lift u.lift y
  have old := bounded_candidate t.lift.lift.lift.lift q.lift.lift.lift.lift j.lift Term.last.simple
  have least := u.lift.ball (t.lift.lift.lift.ball old.neg)
  exact h.conj (t.bex (t.lift.bex (g.conj (least.conj ((simple_fst y).mem b.lift.lift).neg))))

theorem Candidate.named {L k m y : Obj β} (a : Candidate L k m y) : Program m y := by
  obtain ⟨w, _, h⟩ := a.1
  exact (program_iff _ _).2 ⟨w, h⟩

theorem first_name (i : CofinalityIndex β) (hi : i.val < kappa β) :
    ∃ m y : Obj β, Program m y ∧ ¬ Reject (number i) y ∧
      (∀ j, Mem j m → ∀ x, Program j x → Reject (number i) x) ∧
      (fst y).val = (width β i.val).toZFSet := by
  let S := {r : Ordinal.{u} | ∃ hr : r < projectum β,
    ∃ y, Program (point limit (hr.trans_le (projectum_le limit))) y ∧ ¬ Reject (number i) y}
  have ne : S.Nonempty := by
    let v := point limit ((width_spec.1.maps i.val hi).trans_le (projectum_le limit))
    obtain ⟨y, _, ny⟩ := (reject_spec.2 (number i) v).1 ⟨i.val, hi, rfl, rfl⟩
    obtain ⟨k, e⟩ := program_spec.2.onto y
    obtain ⟨r, hr, rfl⟩ := (cut_iff limit (projectum_le limit) _).1 (program_spec.2.domain _ _ e)
    exact ⟨r, hr, y, e, ny⟩
  obtain ⟨r, ⟨hr, y, g, u⟩, least⟩ := wellFounded_lt.has_min S ne
  refine ⟨_, y, g, u, ?_, ?_⟩
  · intro j hj x hx
    obtain ⟨s, hs, rfl⟩ := (cut_iff limit (projectum_le limit) _).1 (program_spec.2.domain _ _ hx)
    exact Classical.byContradiction fun bad => least s ⟨hs, x, hx, bad⟩ ((point_mem limit _ _).1 hj)
  · obtain ⟨j, _, e, v⟩ := (reject_spec.2 (number i) (fst y)).2 ⟨y, rfl, u⟩
    have eq : j = i.val := toZFSet_injective e
    exact v.symm.trans (congrArg (fun j => (width β j).toZFSet) eq)

theorem first_stable (i : CofinalityIndex β) (hi : i.val < kappa β) :
    ∃ N : CofinalityIndex β, ∃ m y : Obj β, (fst y).val = (width β i.val).toZFSet ∧
      ∀ n ≥ N, Mem m (level n) ∧ Mem y (level n) ∧ Candidate (level n) (number i) m y ∧
        ∀ j, Mem j m → ∀ x, Mem x (level n) → ¬ Candidate (level n) (number i) j x := by
  obtain ⟨m, y, g, ny, prev, eq⟩ := first_name i hi
  obtain ⟨w, hw⟩ := (program_iff _ _).1 g
  obtain ⟨r, hr, rfl⟩ := (cut_iff limit (projectum_le limit) _).1 (program_spec.2.domain _ _ g)
  let E := fun j z => ∃ x, Program j x ∧ ErrorCheck (number i) x z
  have e : Native2 Mem E := by
    have t := @Term.coord (Obj β) 2
    exact ((program_spec.1.apply (t 0).lift .last).conj
      (.matrix (error_bounded.apply (.param (number i)) .last (t 1).lift))).ex
  obtain ⟨B, b⟩ := high_collection limit Balanced.large hr e
  obtain ⟨l, bl⟩ := level_cover B
  obtain ⟨s, ms⟩ := level_cover (point limit (hr.trans_le (projectum_le (limit (β := β)))))
  obtain ⟨u, yu⟩ := level_cover y
  obtain ⟨t, wt⟩ := level_cover w
  refine ⟨max l (max s (max u t)), point limit (hr.trans_le (projectum_le limit)),
    y, eq, fun n hn => ?_⟩
  obtain ⟨al, as, au, at'⟩ := (show l ≤ n ∧ s ≤ n ∧ u ≤ n ∧ t ≤ n by
    simpa only [max_le_iff] using hn)
  refine ⟨level_mono as ms, level_mono au yu, ⟨⟨w, level_mono at' wt, hw⟩,
    fun z _ hz => ny ((reject_iff _ _).2 ⟨z, hz⟩)⟩, ?_⟩
  intro j hj x _ c
  obtain ⟨z, a⟩ := (reject_iff _ _).1 (prev j hj x c.named)
  obtain ⟨v, hv, x', gx, err⟩ := b j hj ⟨z, x, c.named, a⟩
  obtain rfl := program_spec.2.single _ _ _ gx c.named
  exact c.2 v ((level_trans n).mem_trans hv (level_mono al bl)) err

theorem eligible_iff (i : CofinalityIndex β) (hi : i.val < kappa β) :
    ∃ N : CofinalityIndex β, ∀ n ≥ N, ∀ a : Obj β, Eligible (level n) (number i) a ↔
      (width β i.val).toZFSet ∉ a.val := by
  obtain ⟨N, m, y, eq, g⟩ := first_stable i hi
  refine ⟨N, fun n hn a => ?_⟩
  obtain ⟨mm, ym, h, t⟩ := g n hn
  rw [← eq]
  constructor
  · rintro ⟨_, j, _, x, hx, e, u, v⟩
    have b := (program_spec (β := β)).2
    obtain ⟨l, hl, rfl⟩ := (cut_iff limit (projectum_le limit) _).1 (b.domain _ _ h.named)
    obtain ⟨r, hr, rfl⟩ := (cut_iff limit (projectum_le limit) _).1 (b.domain _ _ e.named)
    rcases lt_trichotomy l r with lt | rfl | lt
    · exact (u _ ((point_mem limit _ _).2 lt) y ym h).elim
    · exact (b.single _ _ _ e.named h.named) ▸ v
    · exact (t _ ((point_mem limit _ _).2 lt) x hx e).elim
  · exact fun a => ⟨(cut_point limit _).2 hi, _, mm, _, ym, h, t, a⟩

end OrdinalRecursion.HighOrdinal

end
