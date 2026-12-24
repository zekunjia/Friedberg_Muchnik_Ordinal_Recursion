module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowPermission
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.MatchedColors
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.StrictOffers

@[expose] public section

namespace OrdinalRecursion.Splitting.LowCover

open Ordinal Order Eval High Matched Tame

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : sigmaOneCof β < projectum β)
  {A : Obj β → Prop} (D : LowCover A) {E G : Obj β → Obj β → Prop}
  {P q J t : Obj β} {i : Bool}

theorem missed (d : Data D.Free D.j E (D.Seen h) G)
    (p : ∀ x, Mem x P → D.Free x → Part h l (D.Seen h) G i x)
    (u : G t J) (m : Mem q J) (b : Color h (!i) q) (e : fst (snd q) = P) :
    ∀ y, ¬ Win h l (D.Seen h) G (fst q) y := by
  rintro y ⟨s, N, out, w⟩
  have a := out
  obtain ⟨H, _, L, K, A, R, f, g, c, n⟩ := a
  obtain ⟨_, r, mr, eq, z, mz, x, rfl⟩ := edge_of_match h l c n w
  obtain rfl := d.request_eq u m g mr eq
  rw [e] at x
  have paint := d.agree h l f g out mz (p _ x (d.fresh f mz).1)
  cases i
  · exact paint ⟨_, mr, w, b⟩
  · obtain ⟨r, y, t, yes⟩ := paint
    obtain rfl := d.request_eq g mr g y (independent h l (c.edges h l) n w t (.inr rfl)).1
    exact b yes

theorem bounded_tail (d : Data D.Free D.j E (D.Seen h) G)
    (p : ∀ x, Mem x P → D.Early i x ∨ Part h l (D.Seen h) G i x) :
    D.BoundedTail i P := by
  obtain ⟨k, code⟩ := d.codes.onto (pair P (boolObj h (!i)))
  let q := pair k (pair P (boolObj h (!i)))
  have side : Color h (!i) q := by
    unfold Color q
    rw [snd_pair, snd_pair]
    cases i
    · exact rfl
    · exact zero_ne_one h
  have e : fst (snd q) = P := by unfold q; rw [snd_pair, fst_pair]
  obtain ⟨s, J, g, m⟩ := (d.requests.cover q).mp ⟨k, _, rfl, code⟩
  have hs := d.requests.domain _ _ g
  have no := D.missed h l d (fun x b a => (p x b).resolve_left (fun t => D.not_free t a))
    g m side e
  obtain ⟨U, u, _⟩ := D.stages.total _ hs
  obtain ⟨B, y, _⟩ := d.input.total _ hs
  have c := (d.bound g m).1
  refine ⟨s, U, fst q, u, c, fun t L W S f v b => ?_⟩
  obtain ⟨_, j⟩ := D.block_injection h l f b
  apply Listed.injection h l _ j c
  let R := fun r x => ∃ y, D.j x = y ∧ Win h l (D.Seen h) G r y
  have n : Native2 Mem R :=
    ((D.graph.apply (Term.coord 1).lift .last).conj
      ((d.win_native h l).apply (Term.coord 0).lift .last)).ex
  refine ⟨R, n, ?_, ?_⟩
  · rintro r x z ⟨_, rfl, a⟩ ⟨_, rfl, b⟩
    exact D.inj (d.unique h l a b)
  · intro x mx
    obtain ⟨mp, ml, mu, mw⟩ := D.block_labels f b mx
    obtain ⟨a, T, I, M, z, ft, gi, _, mz, rfl, _⟩ :=
      (p x mp).resolve_left (fun early => mw (D.present early f v ml))
    obtain ⟨K, r, pz⟩ := ((d.input.fresh_iff ft).mp mz).1
    have absent : ¬ Mem z B := by
      intro e
      have w := D.seen_sub h y u e
      have k := d.fresh ft mz
      apply mu
      rw [← k.2.1, ← k.2.2]
      exact w
    have lt : Mem s a := by
      rcases Tame.compare hs (d.requests.domain _ _ gi) with lt | rfl | gt
      · exact lt
      · exact (absent ((d.input.total _ hs).unique r y ▸ pz)).elim
      · exact (absent (d.input.increasing _ _ _ _ r y gt pz)).elim
    have mq : Mem q I := d.requests.increasing _ _ _ _ g gi lt m
    obtain ⟨i, ci, win⟩ := d.loses h l gi ft mq mz (e.symm ▸ mp) no
    exact ⟨i, ci, fst z, (d.fresh ft mz).2.1.symm, win⟩

include h l in
theorem assignment :
    ∃ Y, Partition A Y ∧ ∀ i P, positive (Y i) P → D.outer i P := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨E, G, d⟩ := D.matching h
  obtain ⟨Z, z, ok⟩ := D.early_partition h
  let X := Part h l (D.Seen h) G
  have x : Partition D.Free X := d.partition h l
  let Y := fun i y => Z i y ∨ X i y
  have p : Partition A Y := by
    refine ⟨fun i => (z.native i).disj (x.native i), ?_, ?_⟩
    · intro y
      constructor
      · intro a
        by_cases f : D.Free y
        · exact ((x.cover y).mp f).imp Or.inr Or.inr
        · exact ((z.cover y).mp ⟨a, f⟩).imp Or.inl Or.inl
      · have sub (i) : Y i y → A y := fun o => o.elim (fun t => (z.subset i t).1)
          (fun t => (D.free_sub (x.subset i t)).1)
        exact fun r => r.elim (sub false) (sub true)
    · rintro y (a | a) (b | b)
      · exact z.disjoint y a b
      · exact (z.subset _ a).2 (x.subset _ b)
      · exact (z.subset _ b).2 (x.subset _ a)
      · exact x.disjoint y a b
  refine ⟨Y, p, fun i P m => ⟨?_, D.bounded_tail h l d
    (fun y k => (m y k).imp (ok i y) id)⟩⟩
  intro y b
  refine ⟨p.subset i (m y b), (m y b).imp (fun a => D.permission (ok i y a))
    (fun a => (D.free_sub (x.subset i a)).2)⟩

include h l in
theorem sandwich :
    ∃ Y, Partition A Y ∧ ∀ i,
      Offers (D.inner i) (positive (Y i)) ∧ Offers (positive (Y i)) (D.outer i) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨Y, p, sub⟩ := D.assignment h l
  have eq : StrictGraph Mem (Eq (α := Obj β)) :=
    (show Native2 Mem Eq from .matrix (.eq (.coord 0) (.coord 1))).strict
  refine ⟨Y, p, fun i => ⟨?_, ?_⟩⟩
  · let F := fun x => D.O (!i) x ∨ D.R x
    have n : Native1 Mem F := (D.permitted (!i)).disj D.reserve
    refine ⟨fun P U => P = U ∧ negative F P,
      eq.conj ((strict_negative n).apply (.coord 0)), fun P => ?_⟩
    constructor
    · rintro ⟨a, g⟩
      refine ⟨P, ⟨rfl, g⟩, fun y m => ?_⟩
      by_contra no
      have r := (p.other i (a y m) no)
      have t := ((sub (!i) ((ops h).singleton y)
        (fun z hz => by rw [((ops h).singleton_spec _ _).mp hz]; exact r)).1 y
          (((ops h).singleton_spec _ _).mpr rfl)).2
      exact g y m t
    · rintro ⟨_, ⟨rfl, g⟩, q⟩
      exact ⟨fun y m => p.subset i (q y m), g⟩
  · refine ⟨fun P U => P = U ∧ negative (Y (!i)) P,
      eq.conj ((strict_negative (p.native (!i))).apply (.coord 0)), fun P => ?_⟩
    constructor
    · exact fun a => ⟨P, ⟨rfl, fun x m => p.excludes i (a x m)⟩, sub i P a⟩
    · rintro ⟨_, ⟨rfl, g⟩, q, _⟩ y m
      exact by_contra fun no => g y m (p.other i (q y m).1 no)

end OrdinalRecursion.Splitting.LowCover
