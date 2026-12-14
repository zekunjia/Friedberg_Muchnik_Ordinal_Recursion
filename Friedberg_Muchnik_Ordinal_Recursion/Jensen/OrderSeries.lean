module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Auxiliary
public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.OrderStep

namespace OrdinalRecursion.OrderCode

@[expose] public section

universe u

open ZFSet RudExpr Order Ordinal

variable {R S T : ZFSet.{u}} {x y : ZFSet.{u}} {α β ν : Ordinal.{u}}

def instructions : List (RudExpr 2) → RudExpr 1
  | [] => .var 0
  | op :: ops => (instructions ops).after (appendImage op)

def advance : RudExpr 1 := (instructions FamilyBasis.basis).after appendTop

theorem run_after (e f : RudExpr 1) (R : ZFSet.{u}) :
    (e.after f).run R = e.run (f.run R) := eval_after _ _ _

theorem instructions_cons (op : RudExpr 2) (ops : List (RudExpr 2)) (R : ZFSet.{u}) :
    (instructions (op :: ops)).run R = (instructions ops).run ((appendImage op).run R) :=
  run_after _ _ _

theorem instructions_contains (ops : List (RudExpr 2)) (R : ZFSet.{u}) :
    R ⊆ (instructions ops).run R := by
  induction ops generalizing R with
  | nil => exact le_rfl
  | cons op ops ih =>
    rw [instructions_cons]
    intro x hx
    apply ih
    rw [appendImage, run, eval_join]
    exact mem_union.mpr (.inl hx)

theorem advance_contains (R : ZFSet.{u}) : R ⊆ advance.run R := by
  rw [advance, run_after]
  intro x hx
  apply instructions_contains
  rw [appendTop, run, eval_join]
  exact mem_union.mpr (.inl hx)

theorem Ordered.instructions_spec (h : Ordered R) (ops : List (RudExpr 2)) :
    Ordered ((instructions ops).run R) ∧ Initial R ((instructions ops).run R) ∧
    ∀ op ∈ ops, ∀ x ∈ carrier R, ∀ y ∈ carrier R,
      op.eval ![x, y] ∈ carrier ((instructions ops).run R) := by
  induction ops generalizing R with
  | nil => exact ⟨h, .refl _, by simp⟩
  | cons op ops ih =>
    rw [instructions_cons]
    obtain ⟨h₁, h₂, h₃⟩ := h.image op
    obtain ⟨h₄, h₅, h₆⟩ := ih h₁
    refine ⟨h₄, h₂.trans h₅, ?_⟩
    intro e he x hx y hy
    rcases List.mem_cons.mp he with rfl | he
    · apply carrier_mono h₅.subset
      rw [h₃, mem_union]
      exact or_iff_not_imp_left.mpr fun hn =>
        mem_fresh.mpr ⟨⟨x, hx, y, hy, rfl⟩, hn⟩
    · exact h₆ e he x (carrier_mono h₂.subset hx) y (carrier_mono h₂.subset hy)

theorem Ordered.advance_spec (h : Ordered R) :
    Ordered (advance.run R) ∧ Initial R (advance.run R) ∧
    carrier R ∈ carrier (advance.run R) ∧
    ∀ i : Fin 7, ∀ x ∈ carrier R, ∀ y ∈ carrier R,
      (FamilyBasis.basisExpr i).eval ![x, y] ∈ carrier (advance.run R) := by
  rw [advance, run_after]
  obtain ⟨h₁, h₂, h₃⟩ := h.top
  obtain ⟨h₄, h₅, h₆⟩ := h₁.instructions_spec FamilyBasis.basis
  refine ⟨h₄, h₂.trans h₅, carrier_mono h₅.subset ?_, ?_⟩
  · rw [h₃, mem_union]
    exact .inr (mem_singleton.mpr rfl)
  · intro i x hx y hy
    exact h₆ _ (List.get_mem FamilyBasis.basis i) x
      (carrier_mono h₂.subset hx) y (carrier_mono h₂.subset hy)

theorem Ordered.instructions_bound (h : Ordered R) (ops : List (RudExpr 2))
    (hc : RudClosed T) (hm : carrier R ∈ T) (hs : carrier R ⊆ T) :
    carrier ((instructions ops).run R) ∈ T ∧ carrier ((instructions ops).run R) ⊆ T := by
  induction ops generalizing R with
  | nil => exact ⟨hm, hs⟩
  | cons op ops ih =>
    rw [instructions_cons]
    obtain ⟨h₁, _, h₂⟩ := h.image op
    refine ih h₁ ?_ ?_
    · rw [h₂]
      have hi := run_mem (e := imageCode op) hc hm
      have hf : fresh op R = (imageCode op).run (carrier R) \ carrier R := by
        rw [fresh, run, freshCode, eval, eval_after]
        rfl
      rw [hf]
      exact hc.union hm (hc.diff hi hm)
    · rw [h₂]
      intro z hz
      rcases mem_union.mp hz with hz | hz
      · exact hs hz
      obtain ⟨x, hx, y, hy, rfl⟩ := (mem_fresh.mp hz).1
      apply hc
      intro i
      cases i using Fin.cases with
      | zero => exact hs hx
      | succ i =>
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact hs hy

theorem Ordered.advance_bound (h : Ordered R) (hc : RudClosed T)
    (hm : carrier R ∈ T) (hs : carrier R ⊆ T) :
    carrier (advance.run R) ∈ T ∧ carrier (advance.run R) ⊆ T := by
  rw [advance, run_after]
  obtain ⟨h₁, _, h₂⟩ := h.top
  refine h₁.instructions_bound _ hc ?_ ?_
  · rw [h₂]
    exact hc.union hm (hc.singleton hm)
  · rw [h₂]
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · exact hs hz
    · rwa [mem_singleton.mp hz]

noncomputable def graph (ν : Ordinal.{u}) : ZFSet.{u} := Auxiliary.value advance ν

@[simp] theorem graph_zero : graph (0 : Ordinal.{u}) = ∅ := Auxiliary.value_zero _

theorem graph_succ (ν : Ordinal.{u}) : graph (ν + 1) = advance.run (graph ν) :=
  Auxiliary.value_succ _ advance_contains ν

theorem graph_mono (h : α ≤ β) : graph α ⊆ graph β := Auxiliary.value_mono _ h

theorem mem_graph_limit (h : IsSuccLimit ν) :
    x ∈ graph ν ↔ ∃ ξ < ν, x ∈ graph ξ := by
  rw [graph, Auxiliary.value_limit _ h, mem_iUnion]
  exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.property, hi⟩, fun ⟨i, hi, hi'⟩ => ⟨⟨i, hi⟩, hi'⟩⟩

theorem carrier_limit (h : IsSuccLimit ν) :
    x ∈ carrier (graph ν) ↔ ∃ ξ < ν, x ∈ carrier (graph ξ) := by
  simp only [mem_carrier, mem_graph_limit h]

theorem ordered_initial (ν : Ordinal.{u}) :
    Ordered (graph ν) ∧ ∀ ξ < ν, Initial (graph ξ) (graph ν) := by
  induction ν using Ordinal.limitRecOn with
  | zero =>
    rw [graph_zero]
    have hn (x : ZFSet.{u}) : x ∉ carrier ∅ := by simp
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact fun _ _ hx => (hn _ hx).elim
    · rintro _ ⟨x, hx, _⟩
      exact (hn x hx).elim
    · exact fun _ _ hx => (notMem_empty _ hx).elim
    · simp
  | add_one ν ih =>
    rw [graph_succ]
    obtain ⟨ho, hi, _⟩ := ih.1.advance_spec
    refine ⟨ho, ?_⟩
    intro ξ hξ
    rcases (lt_succ_iff.mp hξ).eq_or_lt with rfl | hξ
    · exact hi
    · exact (ih.2 ξ hξ).trans hi
  | limit ν hl ih =>
    have prev (i : Ordinal.{u}) (hi : i < ν) : Initial (graph i) (graph ν) := by
      refine ⟨graph_mono hi.le, ?_⟩
      intro x y hy hxy
      obtain ⟨j, hj, hxy⟩ := (mem_graph_limit hl).mp hxy
      rcases le_or_gt j i with hj' | hi'
      · exact graph_mono hj' hxy
      · exact (ih j hj).2 i hi' |>.previous hy hxy
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, prev⟩
    · intro x y hx _ hxy hyx
      obtain ⟨i, hi, hx⟩ := (carrier_limit hl).mp hx
      have ha := (prev i hi).previous hx hyx
      have hb := (prev i hi).previous ((ih i hi).1.ends ha).1 hxy
      exact (ih i hi).1.antisymm hb ha
    · rintro p ⟨x, hx, hp⟩
      obtain ⟨i, hi, hx⟩ := (carrier_limit hl).mp hx
      obtain ⟨a, ha, hp, hm⟩ := (ih i hi).1.least p ⟨x, hx, hp⟩
      refine ⟨a, carrier_mono (prev i hi).subset ha, hp, ?_⟩
      intro y hy hpy
      obtain ⟨j, hj, hy⟩ := (carrier_limit hl).mp hy
      rcases le_or_gt j i with hj' | hi'
      · exact graph_mono hi.le (hm y (carrier_mono (graph_mono hj') hy) hpy)
      · have hjh := (ih j hj).1
        rcases hjh.total (carrier_mono (graph_mono hi'.le) ha) hy with he | he
        · exact graph_mono hj.le he
        · have hy' := ((ih i hi).1.ends (((ih j hj).2 i hi').previous ha he)).1
          exact graph_mono hi.le (hm y hy' hpy)
    · intro x y hxy
      obtain ⟨i, hi, hxy⟩ := (mem_graph_limit hl).mp hxy
      have he := (ih i hi).1.ends hxy
      exact ⟨carrier_mono (graph_mono hi.le) he.1, carrier_mono (graph_mono hi.le) he.2⟩

theorem graph_ordered (ν : Ordinal.{u}) : Ordered (graph ν) := (ordered_initial ν).1

theorem graph_initial (h : α ≤ β) : Initial (graph α) (graph β) := by
  rcases h.eq_or_lt with rfl | h
  · exact .refl _
  · exact (ordered_initial β).2 α h

end

end OrdinalRecursion.OrderCode
