module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TameStages
public import Friedberg_Muchnik_Ordinal_Recursion.NativeRun.History

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Row

variable {E : Obj β → Obj β → Prop} {G : ObjRel3 β} {t w : Obj β}

def Seen (G : ObjRel3 β) (w t : Obj β) : Prop :=
  ∃ i B, Mem i t ∧ G i t B ∧ Mem w B

def First (G : ObjRel3 β) (w t : Obj β) : Prop :=
  Seen G w t ∧ ∀ s, Mem s t → ¬ Seen G w s

theorem later (g : Approximates E G) {s : Obj β} (a : Seen G w s)
    (ct : Cut (sigmaOneCof β) t) (lt : Mem s t) : Seen G w t := by
  obtain ⟨i, A, m, f, b⟩ := a
  obtain ⟨B, k, _⟩ := g.total i t ct
  exact ⟨_, _, ((ZFSet.isOrdinal_toZFSet _).mem ct).isTransitive.mem_trans m lt, k,
    g.increasing i s t A B f k lt b⟩

theorem first_exists (h : IsSuccLimit β) (pc : projectum β ≤ sigmaOneCof β)
    (e : ListsLevel (projectum β) E) (g : Approximates E G) (w : Obj β) :
    ∃! t, First G w t := by
  obtain ⟨i, m⟩ := e.onto w
  obtain ⟨s, A, f, y⟩ := (g.exact_union i w).mp m
  obtain ⟨a, ha, rfl⟩ := (cut_iff h (projectum_le h) i).mp (e.domain _ _ m)
  obtain ⟨b, hb, rfl⟩ := (cut_iff h (sigmaOneCof_le h) s).mp (g.domain _ _ _ f)
  have hc := (sigmaOneCof_limit h).succ_lt (max_lt (ha.trans_le pc) hb)
  let t := point h (hc.trans_le (sigmaOneCof_le h))
  have ct : Cut (sigmaOneCof β) t := (cut_point h _).mpr hc
  obtain ⟨B, v, _⟩ := g.total (point h (ha.trans_le (projectum_le h))) t ct
  have z : Seen G w t := ⟨_, B, (point_mem h _ _).mpr
    ((le_max_left _ _).trans_lt (lt_succ _)), v, g.increasing _ _ _ _ _ f v
    ((point_mem h _ _).mpr ((le_max_right _ _).trans_lt (lt_succ _))) y⟩

  obtain ⟨r, x, l⟩ := (InvImage.wf (fun i : Obj β => i.val) ZFSet.mem_wf).has_min
    {j | Seen G w j} ⟨t, z⟩
  have cut (j) (p : Seen G w j) : Cut (sigmaOneCof β) j := by
    obtain ⟨_, _, _, q, _⟩ := p
    exact g.domain _ _ _ q
  refine ⟨r, ⟨x, fun j lt a => l j a lt⟩, fun j k => ?_⟩
  rcases Tame.compare (cut j k.1) (cut r x) with m | m | m
  · exact (l j k.1 m).elim
  · exact m
  · exact (k.2 r m x).elim

theorem first_native (h : IsSuccLimit β) (g : Approximates E G) : Native2 Mem (First G) := by
  let v := coords (α := Obj β) 2
  have w := @Term.coord (Obj β) 2 0
  have t := @Term.coord (Obj β) 2 1
  have s := Term.last (v := v)
  have i := Term.last (v := Bind v)
  have a := ((SigmaOne.matrix (Bounded.mem s.lift t.lift.lift)).conj
    ((g.native.apply s.lift t.lift.lift i).conj (.matrix (.mem w.lift.lift i)))).ex.ex
  have b := ((g.native.apply i.lift s.lift.lift .last).conj
    (.matrix (.neg (.mem w.lift.lift.lift .last)))).ex
  have n := SigmaOne.forall_below_sigmaOneCof h
    (SigmaOne.forall_below_sigmaOneCof h b s) t
  apply (a.conj n).congr
  intro x
  refine and_congr_right fun seen => ?_
  obtain ⟨_, _, _, f, _⟩ := seen
  have ct := g.domain _ _ _ f
  constructor
  · rintro ⟨_, all⟩ j l ⟨k, B, m, e, z⟩
    obtain ⟨A, q, no⟩ := (all j l).2 k m
    exact no ((g.total k j (ct.of_mem l)).unique e q ▸ z)
  · intro all
    refine ⟨ct, fun j l => ⟨ct.of_mem l, fun k m => ?_⟩⟩
    obtain ⟨A, q, _⟩ := g.total k j (ct.of_mem l)
    exact ⟨A, q, fun z => all j l ⟨k, A, m, q, z⟩⟩

theorem forall_seen (h : IsSuccLimit β) (e : ListsLevel (projectum β) E)
    (g : Approximates E G) {R : ObjRel3 β} (n : Native3 Mem R) :
    Native2 Mem (fun m t => Cut (sigmaOneCof β) t ∧ ∀ w, Seen G w t → R m t w) := by
  let v := coords (α := Obj β) 2
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have m := @Term.coord (Obj β) 2 0
  have t := @Term.coord (Obj β) 2 1
  have i := Term.last (v := v)
  have b := Term.last (v := Bind v)
  have z := SigmaOne.matrix (R := Mem) (Bounded.ball b (Bounded.neg (.mem .last b.lift)))
  have a := ((SigmaOne.matrix (Bounded.mem .last b.lift)).conj
    (n.apply m.lift.lift.lift t.lift.lift.lift .last)).ex
  have k := ((g.native.apply i.lift t.lift.lift b).conj (z.disj a)).ex
  apply (SigmaOne.forall_below_sigmaOneCof h k t).congr
  intro x
  refine and_congr_right fun ct => ?_
  constructor
  · rintro all w ⟨j, A, l, f, q⟩
    obtain ⟨B, u, dis⟩ := all j l
    have r : Mem w B := by rw [show B = A from (g.total j _ ct).unique u f]; exact q
    obtain ⟨v, mv, hv⟩ := dis.resolve_left (fun no => no w r r)
    have eq := e.single j w v ((g.exact_union _ _).mpr ⟨_, _, u, r⟩)
      ((g.exact_union _ _).mpr ⟨_, _, u, mv⟩)
    exact eq.symm ▸ hv
  · intro all j l
    obtain ⟨A, f, _⟩ := g.total j _ ct
    refine ⟨A, f, ?_⟩
    by_cases q : ∃ w, Mem w A
    · obtain ⟨w, r⟩ := q
      exact .inr ⟨w, r, all w ⟨j, A, l, f, r⟩⟩
    · exact .inl fun w r _ => q ⟨w, r⟩

end Row

theorem omit_tail (h : IsSuccLimit β) (pc : projectum β ≤ sigmaOneCof β) :
    ∃ ℓ : Obj β → Obj β, Native2 Mem (fun w t => ℓ w = t) ∧
      (∀ w, Cut (sigmaOneCof β) (ℓ w)) ∧
      ∀ (C : Obj β → Obj β → Prop) (a : Obj β → Obj β → Obj β),
        Native2 Mem (fun m w => ¬ C m w) → Native3 Mem (fun m w t => a m w = t) →
        Native2 Mem (fun m t => Cut (sigmaOneCof β) t ∧
          ∀ w, C m w → Mem t (ℓ w) ∨ Mem t (a m w)) := by
  obtain ⟨E, ne, e⟩ := names h
  obtain ⟨G, g⟩ := native_stages h ne
  choose ℓ first uniq using Row.first_exists h pc e g
  have cut (w) : Cut (sigmaOneCof β) (ℓ w) := by
    obtain ⟨_, _, _, f, _⟩ := (first w).1
    exact g.domain _ _ _ f
  refine ⟨ℓ, (Row.first_native h g).congr (fun x => ⟨fun a => (uniq _ _ a).symm,
    fun b => by change ℓ (x 0) = x 1 at b; exact b ▸ first (x 0)⟩), cut, ?_⟩
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  intro C a neg n
  have r : Native3 Mem (fun m t w => ¬ C m w ∨ Mem t (a m w)) := by
    have i := @Term.coord (Obj β) 3
    refine ((neg.apply (i 0) (i 2)).disj (((n.apply (i 0).lift (i 2).lift .last).conj
      (.matrix (.mem (i 1).lift .last))).ex)).congr ?_
    intro x
    exact or_congr Iff.rfl ⟨fun ⟨_, eq, b⟩ => by rw [eq]; exact b, fun b => ⟨_, rfl, b⟩⟩
  apply (Row.forall_seen h e g r).congr
  intro x
  refine and_congr_right fun ct => ?_
  constructor
  · intro all w c
    rcases Tame.compare ct (cut w) with b | b | b
    · exact .inl b
    · exact .inr ((all w (b.symm ▸ (first w).1)).resolve_left (not_not.mpr c))
    · exact .inr ((all w (Row.later g (first w).1 ct b)).resolve_left (not_not.mpr c))
  · intro f w v
    exact or_iff_not_imp_left.mpr fun nn =>
      (f w (not_not.mp nn)).resolve_left fun l => (first w).2 _ l v

end OrdinalRecursion.Splitting
