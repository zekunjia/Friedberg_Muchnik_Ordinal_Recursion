module

public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.Levels

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet

universe u
variable {β δ γ ρ : Ordinal.{u}} {f g : Ordinal.{u} → Ordinal.{u}}

def Graph (δ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) (x y : Obj β) : Prop :=
  ∃ i < δ, i.toZFSet = x.val ∧ (f i).toZFSet = y.val

/-- Both δ and γ are at most β. The restriction of `f` to δ maps δ into γ and has
a Σ₁-definable graph over `S_β`. Values of `f` at ordinals ≥ δ are unrestricted. -/
structure NativeMap (β δ γ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) : Prop where
  dom : δ ≤ β
  cod : γ ≤ β
  maps : ∀ i < δ, f i < γ
  native : Native2 (@Mem β) (Graph δ f)

theorem NativeMap.identity (h : IsSuccLimit β) (b : δ ≤ β) : NativeMap β δ δ id := by
  refine ⟨b, b, fun _ a => a, ?_⟩
  have t := @Term.coord (Obj β) 2
  refine SigmaOne.matrix (((Bounded.cut h b (t 0)).conj (.eq (t 0) (t 1))).congr ?_)
  intro w
  constructor
  · rintro ⟨a, e⟩
    obtain ⟨i, hi, r⟩ := mem_toZFSet_iff.1 a
    exact ⟨i, hi, r, r.trans (congrArg Subtype.val e)⟩
  · rintro ⟨i, hi, a, e⟩
    exact ⟨mem_toZFSet_iff.2 ⟨i, hi, a⟩, Subtype.ext (a.symm.trans e)⟩

theorem NativeMap.restrict (h : IsSuccLimit β) (hf : NativeMap β δ γ f) (b : ρ ≤ δ) :
    NativeMap β ρ γ f := by
  refine ⟨b.trans hf.dom, hf.cod, fun i hi => hf.maps i (hi.trans_le b), ?_⟩
  have a := Bounded.cut h (b.trans hf.dom) (@Term.coord (Obj β) 2 0)
  refine (hf.native.apply (.coord 0) (.coord 1) |>.conj (.matrix a)).congr ?_
  intro w
  constructor
  · rintro ⟨⟨i, _, r, e⟩, t⟩
    exact ⟨i, toZFSet_mem_toZFSet_iff.1 (r.symm ▸ t : i.toZFSet ∈ ρ.toZFSet), r, e⟩
  · rintro ⟨i, hi, r, e⟩
    exact ⟨⟨i, hi.trans_le b, r, e⟩, mem_toZFSet_iff.2 ⟨i, hi, r⟩⟩

theorem NativeMap.comp (h : IsSuccLimit β) (hg : NativeMap β γ ρ g)
    (hf : NativeMap β δ γ f) : NativeMap β δ ρ (g ∘ f) := by
  refine ⟨hf.dom, hg.cod, fun i hi => hg.maps _ (hf.maps i hi), ?_⟩
  have t := @Term.coord (Obj β) 2
  refine ((hf.native.apply (t 0).lift .last).conj
    (hg.native.apply .last (t 1).lift)).ex.congr ?_
  intro w
  constructor
  · rintro ⟨_, ⟨i, hi, a, b⟩, j, _, c, d⟩
    have e := toZFSet_injective (c.trans b.symm)
    subst j
    exact ⟨i, hi, a, d⟩
  · rintro ⟨i, hi, a, b⟩
    exact ⟨point h ((hf.maps i hi).trans_le hf.cod), ⟨i, hi, a, rfl⟩,
      f i, hf.maps i hi, rfl, b⟩

theorem NativeMap.complement (h : IsSuccLimit β) (hf : NativeMap β δ γ f) :
    Native2 (@Mem β) (fun x y => Cut δ x ∧ ¬ Graph δ f x y) := by
  have t := @Term.coord (Obj β) 2
  refine ((hf.native.apply (t 0).lift .last).conj
    (.matrix (.neg (.eq .last (t 1).lift)))).ex.congr ?_
  intro w
  constructor
  · rintro ⟨z, ⟨i, hi, a, b⟩, ne⟩
    refine ⟨mem_toZFSet_iff.2 ⟨i, hi, a⟩, ?_⟩
    rintro ⟨j, _, c, d⟩
    have e := toZFSet_injective (c.trans a.symm)
    subst j
    exact ne (Subtype.ext (b.symm.trans d))
  · rintro ⟨cx, ng⟩
    obtain ⟨i, hi, a⟩ := mem_toZFSet_iff.1 cx
    refine ⟨point h ((hf.maps i hi).trans_le hf.cod), ⟨i, hi, a, rfl⟩, ?_⟩
    exact fun e => ng ⟨i, hi, a, congrArg Subtype.val e⟩

def SuccessorGraph (x y : Obj β) : Prop :=
  Mem x y ∧ (∀ a, Mem a x → Mem a y) ∧ ∀ a, Mem a y → a = x ∨ Mem a x

theorem Bounded.successor {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
    {x y : Γ → Obj β} (hx : Term v x) (hy : Term v y) :
    Bounded Mem v (fun w => SuccessorGraph (x w) (y w)) :=
  .conj (.mem hx hy) <| .conj (.ball hx (.mem .last hy.lift))
    (.ball hy ((Bounded.eq .last hx.lift).disj (.mem .last hx.lift)))

theorem successor_iff (x y : Obj β) : SuccessorGraph x y ↔ insert x.val x.val = y.val := by
  constructor
  · intro a
    apply ZFSet.ext
    intro z
    rw [mem_insert_iff]
    constructor
    · rintro (rfl | e)
      · exact a.1
      · exact a.2.1 (objOfMem (y := x) e) e
    · intro e
      exact (a.2.2 (objOfMem (y := y) e) e).imp (congrArg Subtype.val) id
  · intro e
    refine ⟨show x.val ∈ y.val by rw [← e]; exact mem_insert_iff.2 (.inl rfl), ?_, ?_⟩
    · intro a ha
      change a.val ∈ y.val
      rw [← e]
      exact mem_insert_iff.2 (.inr ha)
    · intro a ha
      change a.val ∈ y.val at ha
      rw [← e, mem_insert_iff] at ha
      exact ha.imp Subtype.ext id

noncomputable def skip (z i : Ordinal.{u}) : Ordinal.{u} :=
  if i < z then i else succ i

theorem skip_avoids (z i : Ordinal.{u}) : skip z i ≠ z := by
  unfold skip
  split
  · exact ne_of_lt (by assumption)
  · exact ne_of_gt ((le_of_not_gt (by assumption)).trans_lt (lt_succ _))

theorem skip_strictMono (z : Ordinal.{u}) : StrictMono (skip z) := by
  intro i j ij
  unfold skip
  split <;> split
  · exact ij
  · exact ij.trans (lt_succ j)
  · exact False.elim (by rename_i a b; exact a (ij.trans b))
  · exact succ_lt_succ_iff.2 ij

theorem skip_native (h : IsSuccLimit β) (hz : γ < β) :
    NativeMap β β β (skip γ) := by
  refine ⟨le_rfl, le_rfl, ?_, ?_⟩
  · intro i hi
    unfold skip
    split
    · exact hi
    · exact h.succ_lt hi
  · have t := @Term.coord (Obj β) 2
    have l := Bounded.cut h hz.le (t 0)
    have a := l.conj (.eq (t 0) (t 1))
    have b := l.neg.conj (.successor (t 0) (t 1))
    refine .matrix (((Bounded.cut h le_rfl (t 0)).conj (a.disj b)).congr ?_)
    intro w
    constructor
    · rintro ⟨x, v⟩
      obtain ⟨i, hi, e⟩ := mem_toZFSet_iff.1 x
      have q : Cut γ (w 0) ↔ i < γ := by
        unfold Cut
        rw [← e, toZFSet_mem_toZFSet_iff]
      refine ⟨i, hi, e, ?_⟩
      rcases v with ⟨lt, eq⟩ | ⟨ge, su⟩
      · rw [skip, ite_eq_left (q.1 lt)]
        exact e.trans (congrArg Subtype.val eq)
      · rw [skip, ite_eq_right (mt q.2 ge), succ_eq_add_one, toZFSet_add_one, e]
        exact (successor_iff _ _).1 su
    · rintro ⟨i, hi, e, a⟩
      refine ⟨mem_toZFSet_iff.2 ⟨i, hi, e⟩, ?_⟩
      have q : Cut γ (w 0) ↔ i < γ := by
        unfold Cut
        rw [← e, toZFSet_mem_toZFSet_iff]
      by_cases lt : i < γ
      · rw [skip, ite_eq_left lt] at a
        exact .inl ⟨q.2 lt, Subtype.ext (e.symm.trans a)⟩
      · rw [skip, ite_eq_right lt, succ_eq_add_one, toZFSet_add_one, e] at a
        exact .inr ⟨mt q.1 lt, (successor_iff _ _).2 a⟩

end OrdinalRecursion
