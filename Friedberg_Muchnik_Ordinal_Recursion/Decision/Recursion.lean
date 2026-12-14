module

public import Friedberg_Muchnik_Ordinal_Recursion.Decision.Rules
public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Carrier
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.NativeTrace

namespace OrdinalRecursion.Decision

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β α γ : Ordinal.{u}} {D C H F x y z : Obj β}
  {A : Obj β → Obj β → Obj β → Prop}

def SmallRows (C : Obj β) (A : Obj β → Obj β → Obj β → Prop) : Prop :=
  ∀ δ < projectum β, ∃ μ < projectum β,
    ∀ x, Cut δ x → ∀ F y, Mem y C → A x F y → Cut μ y

theorem smallRows_of_bound {μ : Ordinal.{u}} (hm : μ < projectum β)
    (sub : C.val ⊆ μ.toZFSet) : SmallRows C A :=
  fun _ _ => ⟨μ, hm, fun _ _ _ _ hy _ => sub hy⟩

theorem Solves.in_carrier (h : IsSuccLimit β) (l : CofBelow β) (small : SmallRows C A)
    (ha : α < projectum β) (v : Solves A (point h (ha.trans (l.proper h))) C H) :
    H.val ∈ S (projectum β) := by
  obtain ⟨μ, hm, bound⟩ := small α ha
  apply l.relation_carrier h (uniformization h) (max_lt ha hm) H.property
  intro z hz
  let t := objOfMem (y := H) hz
  obtain ⟨x, hx, y, hy, e⟩ := v.1 t hz
  have ex : z = ZFSet.pair x.val y.val := congrArg Subtype.val e
  have hr : RowAt H x y := by rw [RowAt, ← e]; exact hz
  have cy := bound x hx _ y hy ((v.2 _ hx _ hy).mp hr)
  rw [ex]
  exact pair_mem_prod.mpr ⟨toZFSet_subset_toZFSet_iff.mpr (le_max_left _ _) hx,
    toZFSet_subset_toZFSet_iff.mpr (le_max_right _ _) cy⟩

noncomputable def append (H x F : Obj β) : Obj β :=
  ⟨H.val ∪ ZFSet.prod {x.val} F.val,
    union_mem_S H.property ((S_rudClosed β).prod (singleton_mem_S x.property) F.property)⟩

theorem mem_append :
    Mem z (append H x F) ↔ Mem z H ∨ ∃ y, Mem y F ∧ z = Eval.pair x y := by
  unfold Mem append
  rw [mem_union, mem_prod]
  apply or_congr_right
  constructor
  · rintro ⟨a, ha, b, hb, e⟩
    rw [mem_singleton] at ha
    subst a
    exact ⟨objOfMem (y := F) hb, hb, Subtype.ext e⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨_, mem_singleton.mpr rfl, b.val, hb, rfl⟩

theorem append_row :
    RowAt (append H x F) z y ↔ RowAt H z y ∨ (z = x ∧ Mem y F) := by
  rw [RowAt, mem_append]
  constructor
  · rintro (e | ⟨b, hb, eq⟩)
    · exact Or.inl e
    · obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp eq
      exact Or.inr ⟨rfl, hb⟩
  · rintro (he | ⟨rfl, hy⟩)
    · exact Or.inl he
    · exact Or.inr ⟨y, hy, rfl⟩

theorem cut_append (ne : ¬Mem x D) : cut D (append H x F) = cut D H := by
  apply cut_eq
  intro z hz y
  rw [append_row]
  exact or_iff_left fun t => ne (t.1 ▸ hz)

theorem LocalRule.extend (h : IsSuccLimit β) (a : LocalRule A) (hs : succ α < β)
    (v : Solves A (point h ((lt_succ α).trans hs)) C H) :
    ∃ H', Solves A (point h hs) C H' := by
  have ha := (lt_succ α).trans hs
  let D := point h ha
  obtain ⟨F, e⟩ := Bounded.separate (p := A D H)
    (a.apply (Term.param D).simple (Term.param H).simple (Term.coord 0).simple) C
  refine ⟨append H D F, ?_, ?_⟩
  · intro z hz
    rcases mem_append.mp hz with old | ⟨y, hy, rfl⟩
    · obtain ⟨x, hx, y, hy, he⟩ := v.1 _ old
      exact ⟨x, toZFSet_subset_toZFSet_iff.mpr (lt_succ α).le hx, y, hy, he⟩
    · exact ⟨D, (point_mem h _ _).mpr (lt_succ α), y, ((e y).mp hy).1, rfl⟩
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := (cut_iff h hs.le x).mp hx
    have le := lt_succ_iff.mp hi
    have ne : ¬Mem D (point h (hi.trans hs)) :=
      fun ht => le.not_gt ((point_mem h _ _).mp ht)
    rw [cut_append ne, append_row]
    rcases le.eq_or_lt with rfl | lt
    · have no : ¬ RowAt H D y := fun he =>
        lt_irrefl _ ((point_mem h _ _).mp (v.1.row he).1)
      rw [v.1.cut_eq, or_iff_right no, and_iff_right rfl, e, and_iff_right hy]
    · have diff : point h (hi.trans hs) ≠ D := fun t => lt.ne ((point_eq h _ _).mp t)
      rw [or_iff_left (fun t => diff t.1)]
      exact v.2 _ ((point_mem h _ _).mpr lt) y hy

theorem LocalRule.collect (h : IsSuccLimit β) (l : CofBelow β)
    (a : LocalRule A) (small : SmallRows C A) (ha : α ≤ projectum β) :
    ∃ H : Obj β, ∀ z, Mem z H ↔
      ∃ i, ∃ hi : i < α, ∃ F, Solves A (point h (hi.trans (ha.trans_lt (l.proper h)))) C F ∧
        Mem z F := by
  have hb := ha.trans_lt (l.proper h)
  let T : Obj β := ⟨S (projectum β), by
    rw [← C_eq_S (projectum_limit h)]
    exact (C_mem_S h).mpr (l.proper h)⟩
  let p := fun z : Obj β => ∃ x, Mem x (point h hb) ∧
    ∃ F, Mem F T ∧ Solves A x C F ∧ Mem z F
  have b : Bounded Mem (coords 1) (fun w => p (w 0)) := by
    have z := @Term.coord (Obj β) 1 0
    have x := Term.last (v := coords (α := Obj β) 1)
    exact (Term.param (point h hb)).simple.bex ((Term.param T).simple.bex
      ((a.bounded_solves x.lift (.param C) .last).conj (.mem z.lift.lift .last)))
  obtain ⟨H, he⟩ := Bounded.separate (p := p) b T
  refine ⟨H, fun z => ?_⟩
  rw [he]
  constructor
  · rintro ⟨_, x, hx, F, _, v, hz⟩
    obtain ⟨i, hi, rfl⟩ := (cut_iff h hb.le x).mp hx
    exact ⟨i, hi, F, v, hz⟩
  · rintro ⟨i, hi, F, v, hz⟩
    have ht := v.in_carrier h l small (hi.trans_le ha)
    exact ⟨(S_transitive _).mem_trans hz ht, point h (hi.trans hb), (point_mem h _ _).mpr hi,
      F, ht, v, hz⟩

theorem LocalRule.limit (h : IsSuccLimit β) (l : CofBelow β) (a : LocalRule A)
    (small : SmallRows C A) (ha : α ≤ projectum β) (hl : IsSuccLimit α)
    (ih : ∀ j, ∀ hj : j < α,
      ∃ F, Solves A (point h (hj.trans (ha.trans_lt (l.proper h)))) C F) :
    ∃ H, Solves A (point h (ha.trans_lt (l.proper h))) C H := by
  have hb := ha.trans_lt (l.proper h)
  obtain ⟨H, he⟩ := a.collect h l small ha
  have agrees {i} {F : Obj β} (hi : i < α) (v : Solves A (point h (hi.trans hb)) C F)
      (x : Obj β) (hx : Mem x (point h (hi.trans hb))) (y : Obj β) :
      RowAt H x y ↔ RowAt F x y := by
    constructor
    · intro e
      obtain ⟨j, hj, G, w, eg⟩ := (he _).mp e
      have hx' := (w.1.row eg).1
      obtain ⟨k, hk, rfl⟩ := (cut_iff h (hi.trans hb).le x).mp hx
      exact (w.agree h _ _ v ((point_mem h _ _).mp hx') hk y).mp eg
    · exact fun e => (he _).mpr ⟨i, hi, F, v, e⟩
  refine ⟨H, ?_, ?_⟩
  · intro z hz
    obtain ⟨j, hj, F, v, et⟩ := (he _).mp hz
    obtain ⟨x, hx, y, hy, e⟩ := v.1 z et
    exact ⟨x, toZFSet_subset_toZFSet_iff.mpr hj.le hx, y, hy, e⟩
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := (cut_iff h hb.le x).mp hx
    have hs := hl.succ_lt hi
    obtain ⟨F, v⟩ := ih _ hs
    have hc : cut (point h (hi.trans hb)) H = cut (point h (hi.trans hb)) F := by
      apply cut_eq
      intro z hz
      exact agrees hs v z (toZFSet_subset_toZFSet_iff.mpr (lt_succ i).le hz)
    rw [hc, agrees hs v _ ((point_mem h _ _).mpr (lt_succ i))]
    exact v.2 _ ((point_mem h _ _).mpr (lt_succ i)) y hy

theorem LocalRule.exists (h : IsSuccLimit β) (l : CofBelow β) (a : LocalRule A)
    (small : SmallRows C A) (ha : α ≤ projectum β) :
    ∃ H, Solves A (point h (ha.trans_lt (l.proper h))) C H := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    refine ⟨(ops h).empty, fun z hz => ((ops h).empty_spec z hz).elim, ?_⟩
    intro x hx
    obtain ⟨i, hi, _⟩ := mem_toZFSet_iff.mp (show Cut 0 x from hx)
    exact (hi.not_ge zero_le).elim
  | add_one α ih =>
    obtain ⟨H, v⟩ := ih ((lt_succ α).le.trans ha)
    exact a.extend h (ha.trans_lt (l.proper h)) v
  | limit α hl ih => exact a.limit h l small ha hl (fun j hj => ih j hj (hj.le.trans ha))

theorem LocalRule.recursion (h : IsSuccLimit β) (l : CofBelow β)
    (a : LocalRule A) (small : SmallRows C A) :
    ∃! H, Solves A (point h (l.proper h)) C H := by
  obtain ⟨H, v⟩ := a.exists h l small le_rfl
  exact ⟨H, v, fun _ w => w.unique h _ v⟩

end

end OrdinalRecursion.Decision
