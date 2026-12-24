module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Supports
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.NativeStages
public import Friedberg_Muchnik_Ordinal_Recursion.High.Objects

@[expose] public section

namespace OrdinalRecursion.Splitting.Tame

open Ordinal Order Eval High ExhaustionProof

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) {X : Obj β → Prop}
  {s t x L A : Obj β}

theorem compare {δ : Ordinal.{u}} (hs : Cut δ s) (ht : Cut δ t) :
    Mem s t ∨ s = t ∨ Mem t s := by
  obtain ⟨i, _, e⟩ := mem_toZFSet_iff.mp hs
  obtain ⟨j, _, f⟩ := mem_toZFSet_iff.mp ht
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact .inl (by unfold Mem; rw [← e, ← f]; exact toZFSet_mem_toZFSet_iff.mpr lt)
  · exact .inr (.inl (Subtype.ext (e.symm.trans f)))
  · exact .inr (.inr (by unfold Mem; rw [← f, ← e]; exact toZFSet_mem_toZFSet_iff.mpr gt))

theorem earlier {δ : Ordinal.{u}} (m : Mem t s) (hs : Cut δ s) : Cut δ t :=
  (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans m hs

structure Stages (X : Obj β → Prop) (F : Obj β → Obj β → Prop) : Prop where
  native : Native2 Mem F
  domain : ∀ s A, F s A → Cut (sigmaOneCof β) s
  total : TotalOn (sigmaOneCof β) F
  increasing : ∀ s t A B, F s A → F t B → Mem s t → A.val ⊆ B.val
  cover : ∀ x, X x ↔ ∃ s A, F s A ∧ Mem x A

include h in
theorem stages (n : Native1 Mem X) : ∃ F, Stages X F := by
  have lifted : Native2 Mem (fun _ x => X x) := n.apply (.coord 1)
  obtain ⟨G, g⟩ := native_stages h lifted
  let a := (ops h).empty
  exact ⟨G a, g.native.apply (.param a) (.coord 0) (.coord 1), g.domain a, g.total a,
    g.increasing a, g.exact_union a⟩

variable {F : Obj β → Obj β → Prop}

def Fresh (F : Obj β → Obj β → Prop) (s L : Obj β) : Prop :=
  ∃ A G, F s A ∧ Restricted (sigmaOneCof β) F s G ∧ L = remove A (flatten G)

include h in
theorem Stages.fresh_native (d : Stages X F) : Native2 Mem (Fresh F) := by
  have t := @Term.coord (Obj β) 2
  have a := (Term.last (v := coords (α := Obj β) 2)).lift
  have g := unary unionCode (Term.last (v := Bind (coords (α := Obj β) 2))).simple
  have r := restriction_native h (sigmaOneCof_le h) d.native d.total
  exact ((d.native.apply (t 0).lift.lift a).conj ((r.apply (t 0).lift.lift .last).conj
    (.matrix ((t 1).lift.lift.simple.eq (simple_remove a.simple g))))).ex.ex

include h in
theorem Stages.fresh_total (d : Stages X F) : TotalOn (sigmaOneCof β) (Fresh F) := by
  intro i c
  obtain ⟨A, a, ua⟩ := d.total i c
  obtain ⟨G, g, ug⟩ := restriction_total h d.native d.total (D := i) ⟨c, fun _ m => earlier m c⟩
  refine ⟨_, ⟨A, G, a, g, rfl⟩, ?_⟩
  rintro _ ⟨B, H, b, r, rfl⟩
  rw [ua B b, ug H r]

theorem Stages.fresh_iff (d : Stages X F) (f : Fresh F s L) :
    Mem x L ↔ (∃ A, F s A ∧ Mem x A) ∧ ¬ ∃ t B, Mem t s ∧ F t B ∧ Mem x B := by
  obtain ⟨A, G, a, g, rfl⟩ := f
  rw [mem_remove]
  have eq : Mem x (flatten G) ↔ ∃ t B, Mem t s ∧ F t B ∧ Mem x B := by
    constructor
    · intro m
      obtain ⟨i, b, p, y⟩ := mem_flatten.mp m
      obtain ⟨t, mt, B, u, e⟩ := (g.2 (objOfMem (y := G) p)).mp p
      have z := ZFSet.pair_inj.mp (congrArg Subtype.val e)
      exact ⟨t, B, mt, u, by unfold Mem; rw [← z.2]; exact y⟩
    · rintro ⟨t, B, mt, u, y⟩
      have p := (g.2 (pair t B)).mpr ⟨t, mt, B, u, rfl⟩
      exact mem_flatten.mpr ⟨t.val, B.val, p, y⟩
  rw [eq]
  apply and_congr_left
  intro _
  exact ⟨fun m => ⟨_, a, m⟩, fun ⟨B, b, m⟩ => by
    have e := (d.total s g.1.1).unique b a
    exact e ▸ m⟩

theorem Stages.unique_time (d : Stages X F) {M : Obj β}
    (f : Fresh F s L) (g : Fresh F t M) (a : Mem x L) (b : Mem x M) : s = t := by
  obtain ⟨⟨A, u, y⟩, e⟩ := (d.fresh_iff f).mp a
  obtain ⟨⟨B, v, z⟩, r⟩ := (d.fresh_iff g).mp b
  rcases compare (d.domain _ _ u) (d.domain _ _ v) with i | i | i
  · exact (r ⟨_, _, i, u, y⟩).elim
  · exact i
  · exact (e ⟨_, _, i, v, z⟩).elim

include h in
theorem Stages.first (d : Stages X F) (a : X x) : ∃ s L, Fresh F s L ∧ Mem x L := by
  obtain ⟨s, ⟨A, u, m⟩, first⟩ :=
    (InvImage.wf (fun i : Obj β => i.val) ZFSet.mem_wf).has_min
      {i | ∃ A, F i A ∧ Mem x A} ((d.cover x).mp a)
  obtain ⟨L, g, _⟩ := d.fresh_total h s (d.domain _ _ u)
  exact ⟨_, _, g, (d.fresh_iff g).mpr ⟨⟨_, u, m⟩,
    fun ⟨t, B, y, v, b⟩ => first t ⟨B, v, b⟩ y⟩⟩

include h in
theorem bound_stages {δ : Ordinal.{u}} (lt : δ < projectum β) (lc : δ < sigmaOneCof β)
    {R : Obj β → Obj β → Prop} (n : Native2 Mem R)
    (one : ∀ i s t, R i s → R i t → s = t) :
    ∃ b, Cut (sigmaOneCof β) b ∧ ∀ i t, Cut δ i → Cut (sigmaOneCof β) t → R i t → Mem t b := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨V, v⟩ := native_exhaustion h
  let E := fun i B => ∃ s, R i s ∧ V s B
  have e : Native2 Mem E := ((n.apply (Term.coord 0).lift .last).conj
    (v.native.apply .last (Term.coord 1).lift)).ex
  obtain ⟨D, r⟩ := high_ordinal_trace h lt
    (show Native1 Mem (fun i => ∃ B, E i B) from (e.apply (Term.coord 0).lift .last).ex)
  let G := fun i B => E i B ∨ ¬ Mem i D
  have g : Native2 Mem G := SigmaOne.disj e (.matrix (.neg (.mem (.coord 0) (.param D))))
  obtain ⟨C, c⟩ := proper_native_collection h lc g (fun i m => by
    by_cases a : Mem i D
    · obtain ⟨B, b⟩ := ((r i).mpr a).2
      exact ⟨B, .inl b⟩
    · exact ⟨D, .inr a⟩)
  obtain ⟨b, U, u, z⟩ := v.covers C
  refine ⟨b, v.domain _ _ u, fun i t a b' y => ?_⟩
  obtain ⟨B, p, _⟩ := v.total t b'
  obtain ⟨L, m, g'⟩ := c i a
  obtain ⟨s, w, k⟩ := g'.resolve_right (not_not.mpr ((r i).mp ⟨a, B, t, y, p⟩))
  obtain rfl := one i s t w y
  have inside : Mem L U := (v.transitive _ _ u).mem_trans m z
  rcases compare b' (v.domain _ _ u) with before | rfl | after
  · exact before
  · exact (ZFSet.mem_irrefl U.val ((v.total _ b').unique k u ▸ inside : Mem U U)).elim
  · exact (ZFSet.mem_irrefl L.val (v.increasing _ _ _ _ u k after inside)).elim

end OrdinalRecursion.Splitting.Tame
