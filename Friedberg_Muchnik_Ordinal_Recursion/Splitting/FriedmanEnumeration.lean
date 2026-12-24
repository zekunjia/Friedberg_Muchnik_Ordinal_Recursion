module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanOrdinal

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β ι : Ordinal.{u}}

noncomputable def space (h : IsSuccLimit β) (b : alpha < β) : Obj β :=
  ⟨S alpha, by rw [← C_eq_S alpha_limit]; exact (C_mem_S h).mpr b⟩

def Card (x : Obj β) : Prop := ∃ i < omegaOne, (alephL i).toZFSet = x.val

theorem bounded_card (h : IsSuccLimit β) (b : alpha < β)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x : Γ → Obj β} (hx : Term v x) :
    Bounded Mem v (fun w => Card (x w)) := by
  have y := Term.last (v := v)
  apply ((Bounded.cut h b.le hx).conj ((Bounded.cut h (omega0_le_of_isSuccLimit h) hx).neg.conj
    (.ball hx (.ball (.param (space h b)) (Bounded.injectionTable hx.lift.lift y.lift .last).neg)))).congr
  intro w
  change (Cut alpha (x w) ∧ ¬ Cut ω (x w) ∧ ∀ y, Mem y (x w) →
    ∀ G, Mem G (space h b) → ¬ InjectionTable (x w) y G) ↔ _
  constructor
  · rintro ⟨a, nw, no⟩
    obtain ⟨μ, lt, eq⟩ := (cut_iff h b.le _).mp a
    rw [eq] at nw no
    have card : MCardinal alpha μ := by
      refine ⟨lt, ?_⟩
      rintro δ d ⟨f, m, i⟩
      obtain ⟨G, g⟩ := m.graph
      let F : Obj β := ⟨G.val, S_mono b.le G.property⟩
      have p : InternalMap β μ δ f := ⟨lt.trans b, d.trans (lt.trans b), m.maps, F, g⟩
      exact no _ ((point_mem h _ _).mpr d) F G.property (InjectionTable.of_graph h p i g)
    obtain ⟨j, rfl⟩ := enumOrd_surjective unbounded (show μ ∈ cardinals from
      ⟨le_of_not_gt ((cut_point h _).not.mp nw), (lcard_iff alpha_limit le_rfl lt).mpr card⟩)
    exact ⟨j, alephL_lt.mp lt, congrArg Subtype.val eq.symm⟩
  · rintro ⟨i, hi, e⟩
    have lt := (alephL_lt.mpr hi).trans b
    rw [show x w = point h lt from Subtype.ext e.symm]
    refine ⟨(cut_point h _).mpr (alephL_lt.mpr hi), (cut_point h _).not.mpr
      (alephL_mem i).1.not_gt, ?_⟩
    intro y my G _ p
    obtain ⟨δ, d, rfl⟩ := (cut_iff h lt.le y).mp my
    exact ((alephL_mem i).2 β h lt).2 δ d (p.target h lt (d.trans lt))

def Entry (G x y : Obj β) : Prop :=
    Card y ∧ (∀ i, Mem i x → ∃ z, Mem z y ∧ RowAt G i z) ∧
      ∀ z, Mem z y → Card z → ∃ i, Mem i x ∧ RowAt G i z

def Trace (G : Obj β) : Prop :=
  ∀ x, Cut omegaOne x → ∀ y, Cut alpha y → RowAt G x y → Entry G x y

theorem bounded_entry (h : IsSuccLimit β) (b : alpha < β)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {G X Y : Γ → Obj β}
    (g : Term v G) (x : Term v X) (y : Term v Y) :
    Bounded Mem v (fun w => Entry (G w) (X w) (Y w)) := by
  have z := Term.last (v := v)
  have total := Bounded.ball x
    (y.lift.simple.bex (Bounded.rowAt g.lift.lift z.lift .last))
  have onto := Bounded.ball y ((bounded_card h b z).implies
    (x.lift.simple.bex (Bounded.rowAt g.lift.lift .last z.lift)))
  exact (bounded_card h b y).conj (total.conj onto)

theorem bounded_trace (h : IsSuccLimit β) (b : alpha < β)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {G : Γ → Obj β} (g : Term v G) :
    Bounded Mem v (fun w => Trace (G w)) := by
  have x := Term.last (v := v)
  exact .ball (.param (point h (one_lt_alpha.trans b))) (.ball (.param (point h b))
    ((Bounded.rowAt g.lift.lift x.lift .last).implies (bounded_entry h b g.lift.lift x.lift .last)))

theorem Trace.value {G : Obj β} (t : Trace G) (h : IsSuccLimit β) (b : alpha < β)
    (hi : ι < omegaOne) {y : Obj β}
    (r : Entry G (point h (hi.trans (one_lt_alpha.trans b))) y) :
    (alephL ι).toZFSet = y.val := by
  induction ι using WellFoundedLT.induction generalizing y with
  | ind i ih =>
    obtain ⟨⟨k, hk, e⟩, total, onto⟩ := r
    have l := (alephL_lt.mpr hk).trans b
    obtain rfl := show y = point h l from Subtype.ext e.symm
    rcases lt_trichotomy i k with lt|eq|gt
    · have a := (alephL_lt.mpr hi).trans b
      obtain ⟨x, m, u⟩ := onto (point h a) ((point_mem h _ _).mpr (alephL_mono lt)) ⟨i, hi, rfl⟩
      obtain ⟨j, hj, rfl⟩ := (cut_iff h (hi.trans (one_lt_alpha.trans b)).le _).mp m
      exact (hj.ne (alephL_mono.injective (toZFSet_injective
        (ih j hj (hj.trans hi) (t _ ((cut_point h _).mpr (hj.trans hi)) _
          ((cut_point h _).mpr (alephL_lt.mpr hi)) u))))).elim
    · rw [eq]
      rfl
    · obtain ⟨z, mz, u⟩ := total (point h (hk.trans (one_lt_alpha.trans b)))
        ((point_mem h _ _).mpr gt)
      have cz := (isOrdinal_toZFSet alpha).isTransitive.mem_trans mz
        ((cut_point h l).mpr (alephL_lt.mpr hk))
      have eq : z = point h l := Subtype.ext (ih k gt hk (t _ ((cut_point h _).mpr hk) _ cz u)).symm
      rw [eq] at mz
      exact (lt_irrefl _ ((point_mem h _ _).mp mz)).elim

theorem certificate (h : IsSuccLimit β) (b : alpha < β) (hi : ι < omegaOne)
    (m : InternalMap β ι alpha alephL) :
    ∃ G, Mem G (space h b) ∧ Trace G ∧
      Entry G (point h (hi.trans (one_lt_alpha.trans b))) (point h ((alephL_lt.mpr hi).trans b)) := by
  obtain ⟨G, graph⟩ := m.graph
  have row (x y : Obj β) : RowAt G x y ↔ Graph ι alephL x y := by
    rw [RowAt, Mem, Eval.pair_val, graph]
    constructor
    · rintro ⟨j, hj, eq⟩
      obtain ⟨e, f⟩ := pair_inj.mp eq
      exact ⟨j, hj, e.symm, f.symm⟩
    · rintro ⟨j, hj, e, f⟩
      exact ⟨j, hj, pair_inj.mpr ⟨e.symm, f.symm⟩⟩
  have valid (j) (le : j ≤ ι) :
      Entry G (point h (le.trans_lt (hi.trans (one_lt_alpha.trans b))))
        (point h ((alephL_lt.mpr (le.trans_lt hi)).trans b)) := by
    refine ⟨⟨j, le.trans_lt hi, rfl⟩, ?_, ?_⟩
    · intro x mx
      obtain ⟨k, hk, e⟩ := mem_toZFSet_iff.mp (show x.val ∈ j.toZFSet from mx)
      have l := alephL_mono hk
      refine ⟨point h (l.trans ((alephL_lt.mpr (le.trans_lt hi)).trans b)),
        (point_mem h _ _).mpr l, (row _ _).mpr ⟨k, hk.trans_le le, e, rfl⟩⟩
    · rintro z mz ⟨k, _, e⟩
      have hk := alephL_mono.lt_iff_lt.mp
        (toZFSet_mem_toZFSet_iff.mp (e.symm ▸ mz : (alephL k).toZFSet ∈ (alephL j).toZFSet))
      exact ⟨point h (hk.trans_le (le.trans (hi.trans (one_lt_alpha.trans b)).le)),
        (point_mem h _ _).mpr hk, (row _ _).mpr ⟨k, hk.trans_le le, rfl, e⟩⟩
  refine ⟨G, small_graph (alephL_lt.mpr hi) (alephL_mono.id_le _)
    (fun _ v => alephL_mono v) (G := G) (f := alephL) graph, ?_, valid _ le_rfl⟩
  intro x _ y _ r
  obtain ⟨k, hk, e, f⟩ := (row _ _).mp r
  rw [show x = point h (hk.trans (hi.trans (one_lt_alpha.trans b))) from Subtype.ext e.symm,
    show y = point h ((alephL_lt.mpr (hk.trans hi)).trans b) from Subtype.ext f.symm]
  exact valid _ hk.le

theorem alephL_initial (h : IsSuccLimit β) (b : alpha < β) (le : ι ≤ omegaOne) :
    InternalMap β ι alpha alephL := by
  induction ι using WellFoundedLT.induction with
  | ind i ih =>
    have lt := le.trans_lt (one_lt_alpha.trans b)
    apply InternalMap.of_bounded h lt b (fun _ a => alephL_lt.mpr (a.trans_le le))
    intro Γ v x y hx hy
    have cert := (Term.param (v := v) (space h b)).simple.bex
      ((bounded_trace h b .last).conj (bounded_entry h b .last hx.lift hy.lift))
    apply ((Bounded.cut h lt.le hx).conj cert).congr
    intro w
    constructor
    · rintro ⟨cx, G, _, t, r⟩
      obtain ⟨j, hj, e⟩ := (cut_iff h lt.le _).mp cx
      change Entry G (x w) (y w) at r
      rw [e] at r
      exact ⟨j, hj, congrArg Subtype.val e.symm, t.value h b (hj.trans_le le) r⟩
    · rintro ⟨j, hj, e, f⟩
      have m := hj.trans_le le
      change Cut i (x w) ∧ ∃ G, Mem G (space h b) ∧ Trace G ∧ Entry G (x w) (y w)
      rw [show x w = point h (hj.trans lt) from Subtype.ext e.symm,
        show y w = point h ((alephL_lt.mpr m).trans b) from Subtype.ext f.symm]
      exact ⟨(cut_point h _).mpr hj, certificate h b m (ih j hj m.le)⟩

theorem enumeration (h : IsSuccLimit β) (b : alpha < β) :
    InternalMap β omegaOne alpha alephL := alephL_initial h b le_rfl

theorem projectumCof_le : projectumCof height.{u} ≤ omegaOne := by
  rw [projectumCof, projectum_eq]
  apply recCof_min
  refine ⟨one_lt_alpha.le, _, (enumeration limit proper).native, ?_⟩
  intro j hj
  obtain ⟨i, hi, e⟩ := cofinal hj
  exact ⟨i, hi, e.le⟩

theorem cof_below : CofBelow height.{u} := by
  rw [CofBelow, projectum_eq, sigmaOneCof_eq]
  exact ⟨omega_lt_alpha, projectumCof_le.trans_lt one_lt_alpha⟩

end
end OrdinalRecursion.Splitting.Friedman
