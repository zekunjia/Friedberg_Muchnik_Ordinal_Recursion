module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowCover

@[expose] public section

namespace OrdinalRecursion.Splitting.LowCover

open Ordinal Order Eval High Matched Tame ExhaustionProof

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) {A : Obj β → Prop}
  (D : LowCover A) {s t L W B U z x : Obj β}

noncomputable def label (x : Obj β) := pair (D.j x) x

def Batch (s B : Obj β) : Prop :=
  ∃ L U W, D.T s L ∧ D.V false s U ∧ D.V true s W ∧ B = remove (remove L U) W

def Free (x : Obj β) := ∃ s B, D.Batch s B ∧ Mem (D.label x) B

def Seen (s L : Obj β) :=
  ∃ B G, D.Batch s B ∧ Restricted (sigmaOneCof β) D.Batch s G ∧ L = (ops h).union B (flatten G)

theorem batch_native : Native2 Mem D.Batch := by
  let v := coords (α := Obj β) 2
  have s := (@Term.coord (Obj β) 2 0).lift.lift.lift
  have B := (@Term.coord (Obj β) 2 1).lift.lift.lift
  have L := (Term.last (v := v)).lift.lift
  have U := (Term.last (v := Bind v)).lift
  have W := Term.last (v := Bind (Bind v))
  have m := B.simple.eq (simple_remove (simple_remove L.simple U.simple) W.simple)
  exact ((D.stages.native.apply s L).conj (((D.colors false).native.apply s U).conj
    (((D.colors true).native.apply s W).conj (.matrix m)))).ex.ex.ex

theorem batch_total : TotalOn (sigmaOneCof β) D.Batch := by
  intro s cs
  obtain ⟨L, a, u⟩ := D.stages.total s cs
  obtain ⟨U, b, v⟩ := (D.colors false).total s cs
  obtain ⟨W, c, r⟩ := (D.colors true).total s cs
  refine ⟨_, ⟨L, U, W, a, b, c, rfl⟩, ?_⟩
  rintro _ ⟨L', U', W', a', b', c', rfl⟩
  rw [u L' a', v U' b', r W' c']

theorem batch_domain (b : D.Batch s B) : Cut (sigmaOneCof β) s := by
  obtain ⟨_, _, _, f, _⟩ := b
  exact D.stages.domain _ _ f

theorem batch_sub (b : D.Batch s B) (m : Mem z B) : ∃ L, D.T s L ∧ Mem z L := by
  obtain ⟨L, _, _, f, _, _, rfl⟩ := b
  exact ⟨L, f, (mem_remove.mp (mem_remove.mp m).1).1⟩

theorem free_sub (a : D.Free x) : A x ∧ D.R x := by
  obtain ⟨s, B, b, m⟩ := a
  obtain ⟨L, f, k⟩ := D.batch_sub b m
  simpa only [label, snd_pair] using (D.input f k).1

theorem seen_native : Native2 Mem (D.Seen h) := by
  have t := @Term.coord (Obj β) 2
  have b := (Term.last (v := coords (α := Obj β) 2)).lift
  have a := b.simple
  have g := unary unionCode (Term.last (v := Bind (coords (α := Obj β) 2))).simple
  have y := (t 1).lift.lift
  have q := (a.ball (.mem .last y.lift)).conj ((g.ball (.mem .last y.lift)).conj
    (.ball y ((a.lift.mem_term .last).disj (g.lift.mem_term .last))))
  have n := D.batch_native
  have r := restriction_native h (sigmaOneCof_le h) n D.batch_total
  apply ((n.apply (t 0).lift.lift b).conj
    ((r.apply (t 0).lift.lift .last).conj (.matrix q))).ex.ex.congr
  intro w
  change (∃ B G, D.Batch (w 0) B ∧ Restricted (sigmaOneCof β) D.Batch (w 0) G ∧
    Join Mem (w 1) B (flatten G)) ↔ D.Seen h (w 0) (w 1)
  constructor
  · rintro ⟨B, G, u, v, a, b, c⟩
    exact ⟨B, G, u, v, obj_ext fun z => Iff.trans
      ⟨c z, fun e => e.elim (a z) (b z)⟩ ((ops h).union_spec _ _ _).symm⟩
  · rintro ⟨B, G, u, v, e⟩
    exact ⟨B, G, u, v, e.symm ▸ (ops h).join _ _⟩

theorem seen_total : TotalOn (sigmaOneCof β) (D.Seen h) := by
  intro i c
  obtain ⟨B, b, ub⟩ := D.batch_total i c
  obtain ⟨G, g, ug⟩ := restriction_total h D.batch_native D.batch_total (D := i)
    ⟨c, fun _ m => earlier m c⟩
  refine ⟨_, ⟨B, G, b, g, rfl⟩, ?_⟩
  rintro _ ⟨A, H, a, r, rfl⟩
  rw [ub A a, ug H r]

theorem seen_iff (e : D.Seen h s L) :
    Mem z L ↔ ∃ t B, (Mem t s ∨ t = s) ∧ D.Batch t B ∧ Mem z B := by
  obtain ⟨B, G, b, g, rfl⟩ := e
  rw [(ops h).union_spec]
  constructor
  · rintro (m | m)
    · exact ⟨s, B, .inr rfl, b, m⟩
    · obtain ⟨i, a, p, y⟩ := mem_flatten.mp m
      obtain ⟨t, mt, U, u, e⟩ := (g.2 (objOfMem (y := G) p)).mp p
      have eq := ZFSet.pair_inj.mp (congrArg Subtype.val e)
      exact ⟨t, U, .inl mt, u, by unfold Mem; rw [← eq.2]; exact y⟩
  · rintro ⟨t, U, mt | rfl, u, y⟩
    · have p := (g.2 (pair t U)).mpr ⟨t, mt, U, u, rfl⟩
      exact .inr (mem_flatten.mpr ⟨t.val, U.val, p, y⟩)
    · exact .inl ((D.batch_total _ g.1.1).unique u b ▸ y)

theorem seen_sub (e : D.Seen h s L) (u : D.T s U) (m : Mem z L) : Mem z U := by
  obtain ⟨t, B, r, a, p⟩ := (D.seen_iff h e).mp m
  obtain ⟨W, f, g⟩ := D.batch_sub a p
  rcases r with r | rfl
  · exact D.stages.increasing _ _ _ _ f u r g
  · exact (D.stages.total _ (D.stages.domain _ _ u)).unique f u ▸ g

theorem seen_stages : Stages (Tagged D.Free D.j) (D.Seen h) := by
  refine ⟨D.seen_native h, fun _ _ ⟨_, _, b, _⟩ => D.batch_domain b, D.seen_total h, ?_, ?_⟩
  · intro s t L U a b r z m
    obtain ⟨k, B, e, f, g⟩ := (D.seen_iff h a (z := objOfMem (y := L) m)).mp m
    refine (D.seen_iff h b (z := objOfMem (y := L) m)).mpr ⟨k, B, .inl ?_, f, g⟩
    rcases e with e | rfl
    · have c := D.batch_domain a.choose_spec.choose_spec.1
      obtain ⟨i, _, hs⟩ := mem_toZFSet_iff.mp c
      obtain ⟨j, _, ht⟩ := mem_toZFSet_iff.mp (D.batch_domain b.choose_spec.choose_spec.1)
      unfold Mem at *
      rw [← hs, ← ht] at r
      rw [← hs] at e
      rw [← ht]
      exact (ZFSet.isOrdinal_toZFSet _).isTransitive.mem_trans e r
    · exact r
  · intro z
    constructor
    · rintro ⟨x, ⟨s, B, b, m⟩, rfl⟩
      obtain ⟨L, a, _⟩ := D.seen_total h _ (D.batch_domain b)
      exact ⟨_, _, a, (D.seen_iff h a).mpr ⟨s, B, .inr rfl, b, m⟩⟩
    · rintro ⟨s, L, a, m⟩
      obtain ⟨t, B, _, b, p⟩ := (D.seen_iff h a).mp m
      obtain ⟨W, f, q⟩ := D.batch_sub b p
      have eq := (D.input f q).2
      exact ⟨snd z, ⟨t, B, b, by unfold label; rw [← eq]; exact p⟩, eq⟩

theorem matching : ∃ E G, Data D.Free D.j E (D.Seen h) G := by
  obtain ⟨E, ne, e⟩ := names h
  obtain ⟨G, g⟩ := Tame.stages h ne.pack_pairs
  exact ⟨E, G, ⟨e, D.seen_stages h, g⟩, D.inj, D.graph, D.cut⟩

end OrdinalRecursion.Splitting.LowCover
