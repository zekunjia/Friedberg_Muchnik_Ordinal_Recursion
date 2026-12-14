module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Data
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.EventCodes
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Fields

namespace OrdinalRecursion.Long.Labels

@[expose] public section

open Ordinal Order ZFSet Pairing Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β} (t : Labels h l ρ)
  {n : ℕ} {X : Obj β → Prop} {P : Fin n → Obj β → Obj β → Prop}

include t in
theorem has_pair {x y : Obj β} (hx : Cut ρ x) (hy : Cut ρ y) :
    ∃ d, Cut ρ d ∧ Reads ρ d x y := by
  obtain ⟨a, m, rfl⟩ := (cut_iff h t.card.1.le x).mp hx
  obtain ⟨b, r, rfl⟩ := (cut_iff h t.card.1.le y).mp hy
  have u := code_lt_cardinal h t.card t.infinite m r
  exact ⟨_, (cut_point h (u.trans t.card.1)).mpr u,
    (reads_point h _ _ _).mpr ⟨u, rfl⟩⟩

def OuterExact (_ : Labels h l ρ) (X : Obj β → Prop) (P : Fin n → Obj β → Obj β → Prop)
    (y : Block β) (V : Obj β) : Prop :=
  y.val = 0 ∨ ρ < y.val ∧ IsSuccLimit y.val ∧ ClosedPairs y.val ∧
    (∀ x, Mem x V ↔ Cut y.val x ∧ X x) ∧
    (∀ i x z, x.val ∈ S y.val → Cut (theta β) z → P i x z → Cut y.val z)

def InnerExact (Z : Obj β → Prop) (b : Set.Iio ρ) (U : Obj β) : Prop :=
  t.AboveKappa → OrdinalRecursion.kappa β < b.val ∧ IsSuccLimit b.val ∧ ClosedPairs b.val ∧
    ∀ x, Mem x U ↔ Cut b.val x ∧ Z x

theorem choose_block (a : Block β) (q : StrictPredicate Mem X) (p : ∀ i, StrictGraph Mem (P i))
    (single : ∀ i x y z, P i x y → P i x z → y = z) :
    ∃ (y : Block β) (d V : Obj β), Cut ρ d ∧ t.Attach (blockObj h y) (blockObj h a) d V ∧
      t.OuterExact X P y V := by
  rcases t.mode with ⟨e, _⟩ | ⟨u, s, g, predict⟩
  · have a' : Cut ρ (blockObj h a) := e.symm ▸ blockObj_cut h a
    exact ⟨⟨0, (theta_limit h l).pos⟩, _, _, a', .inl ⟨e, rfl, rfl, rfl⟩, .inl rfl⟩
  · obtain ⟨i, hi, hit⟩ := predict _ q
    obtain ⟨j, hj, close⟩ := s.eventually_closed_family l P p single
    obtain ⟨y, v, lt⟩ := (s.club l).unbounded _ (max_lt (max_lt hi hj) a.property)
    obtain ⟨ij, ay⟩ := max_lt_iff.mp lt
    obtain ⟨iy, jy⟩ := max_lt_iff.mp ij
    let Y : Block β := ⟨y, v.2.1⟩
    obtain ⟨k, V, r, exactV⟩ := hit y v iy
    obtain ⟨m, w⟩ := g.inj_total (blockObj h Y) (blockObj h a)
      (blockObj_cut _ _) ((blockObj_mem h _ _).mpr ay)
    have cm := (g.inj_domain _ _ _ w).2.2
    have ck := (g.list_domain _ _ _ r).2.1
    obtain ⟨d, cd, e⟩ := t.has_pair cm ck
    have t' := s.at_good l v
    exact ⟨Y, d, V, cd, .inr ⟨u.smaller, (point_mem h _ _).mpr v.1, m, cm, k, ck, e, w, r⟩,
      .inr ⟨v.1, t'.limit, t'.closed, exactV, close y v jy⟩⟩

theorem bit_tag (h : IsSuccLimit β) (i : Bool) : Mem (boolObj h i) (Eval.tag h 2) := by
  have w : Decision.two h = Eval.tag h 2 := by
    apply (point_eq h _ _).mpr
    simp [one_add_one_eq_two]
  rw [← w]
  exact Short.bit_mem h _

theorem choose_label (i : Bool) {d : Obj β} (cd : Cut ρ d) (q : StrictPredicate Mem X) :
    ∃ (b : Set.Iio ρ) (U : Obj β), t.Origin (t.labelObj b) (boolObj h i) d U ∧
      t.InnerExact X b U := by
  by_cases m : t.AboveKappa
  · have w := (omega0_le_of_isSuccLimit (kappa_limit h)).trans_lt m
    have u : ρ < theta β ∨ LimitOfCardinals β ρ := by
      rcases t.mode with e | ⟨a, _⟩
      · exact .inr e.2
      · exact .inl a.smaller
    obtain ⟨b, hb, k, lim, cl, _, U, p, e⟩ :=
      t.pred.hit_strict t.card w t.le u (bit_tag h i) cd m q
    exact ⟨⟨b, hb⟩, U, .inl ⟨m, p⟩, fun _ => ⟨k, lim, cl, e⟩⟩
  · obtain ⟨b, hb, r⟩ := t.has_pair (bit_cut h t.infinite i) cd
    obtain ⟨a, rfl⟩ := t.of_label_cut hb
    exact ⟨a, _, .inr ⟨m, rfl, r⟩, fun z => (m z).elim⟩

theorem choose_reports (d : Displays h) (i : Bool) (e : Obj β)
    (q : StrictPredicate Mem X) {Z : Block β → Obj β → Prop}
    (z : ∀ y, StrictPredicate Mem (Z y)) (p : ∀ j, StrictGraph Mem (P j))
    (single : ∀ j a b c, P j a b → P j a c → b = c) :
    ∃ y b, t.Valid y b ∧ t.source y b = i ∧ t.code d y b = e ∧
      (∃ n, ∀ m, n ≤ m → t.Ready d y b m) ∧
      t.OuterExact X P y (t.outer y b) ∧ t.InnerExact (Z y) b (t.inner y b) := by
  obtain ⟨a, r⟩ := d.onto e
  obtain ⟨y, g, V, cg, attach, out⟩ := t.choose_block a q p single
  obtain ⟨b, U, o, ins⟩ := t.choose_label i cg (z y)
  have bit : boolObj h i = boolObj h false ∨ boolObj h i = boolObj h true := by
    cases i
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨v, si, ea, rfl, rfl⟩ := t.spec_iff.mp
    ⟨blockObj_cut h y, t.labelObj_cut b, bit, blockObj_cut h a, g, cg, o, attach⟩
  rw [ea] at r
  exact ⟨y, b, v, ((Short.bit_eq h _ _).mp si).symm, t.code_eq r, t.permanent r, out, ins⟩

end
end OrdinalRecursion.Long.Labels
