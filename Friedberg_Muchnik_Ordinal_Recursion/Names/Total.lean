module

public import Friedberg_Muchnik_Ordinal_Recursion.MatrixTest.RudMatrix
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.NativeStages

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet Pairing

universe u
variable {β : Ordinal.{u}} {F : Obj β → Obj β → Obj β → Prop}
  {E : Obj β → Obj β → Prop}

namespace Names

theorem split (h : IsSuccLimit β) {k : Obj β} (hk : Cut (projectum β) k) :
    ∃ i s, Cut (projectum β) i ∧ Cut (projectum β) s ∧ Decode k i s := by
  have b := projectum_le h
  obtain ⟨a, ha, rfl⟩ := (cut_iff h b k).1 hk
  have l := (fst_le a).trans_lt ha
  have r := (snd_le a).trans_lt ha
  exact ⟨point h (l.trans_le b), point h (r.trans_le b), (cut_point h _).2 l,
    (cut_point h _).2 r, (decode_point h _ _ _).2 (code_unpair a)⟩

theorem join (h : IsSuccLimit β) {i s : Obj β}
    (hi : Cut (projectum β) i) (hs : Cut (projectum β) s) :
    ∃ k, Cut (projectum β) k ∧ Decode k i s := by
  have b := projectum_le h
  obtain ⟨a, ha, rfl⟩ := (cut_iff h b i).1 hi
  obtain ⟨t, ht, rfl⟩ := (cut_iff h b s).1 hs
  have l := code_lt_projectum h ha ht
  exact ⟨point h (l.trans_le b), (cut_point h _).2 l, (decode_point h _ _ _).2 rfl⟩

theorem split_unique {i s a b k : Obj β} (d : Decode k i s) (t : Decode k a b) :
    i = a ∧ s = b := by
  obtain ⟨m, _, u, j, l⟩ := d
  obtain ⟨n, _, v, g, r⟩ := t
  have eq := toZFSet_injective (u.trans v.symm)
  subst n
  exact ⟨Subtype.ext (j.symm.trans g), Subtype.ext (l.symm.trans r)⟩

theorem join_unique {i s k m : Obj β} (d : Decode k i s) (t : Decode m i s) : k = m := by
  obtain ⟨a, _, u, j, l⟩ := d
  obtain ⟨b, _, v, g, r⟩ := t
  have eq := unpair_injective (a₁ := a) (a₂ := b) (Prod.ext
    (toZFSet_injective (j.trans g.symm)) (toZFSet_injective (l.trans r.symm)))
  subst b
  exact Subtype.ext (u.symm.trans v)

def Read (h : IsSuccLimit β) (F : Obj β → Obj β → Obj β → Prop) (i s x : Obj β) : Prop :=
  (¬ Cut (sigmaOneCof β) s ∧ x = (ops h).empty) ∨
    ∃ A, F i s A ∧ (Mem x A ∨ (A = (ops h).empty ∧ x = (ops h).empty))

theorem read_native (h : IsSuccLimit β) (v : Approximates E F) :
    Native3 Mem (Read h F) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have t := @Term.coord (Obj β) 3
  have empty := Bounded.eq (R := Mem) (t 2) (.param (ops h).empty)
  have out := (Bounded.cut h (sigmaOneCof_le h) (t 1)).neg.conj empty
  have right := (Bounded.mem (R := Mem) (t 2).lift .last).disj
    ((Bounded.eq .last (.param (ops h).empty)).conj
      (.eq (t 2).lift (.param (ops h).empty)))
  exact (SigmaOne.matrix out).disj
    ((v.native.apply (t 0).lift (t 1).lift .last).conj (.matrix right)).ex

theorem read_unique (h : IsSuccLimit β) (v : Approximates E F)
    (e : ListsLevel (projectum β) E) (i s : Obj β) : ∃! x, Read h F i s x := by
  by_cases t : Cut (sigmaOneCof β) s
  · obtain ⟨A, f, u⟩ := v.total i s t
    have same (x) : Read h F i s x ↔ Mem x A ∨ (A = (ops h).empty ∧ x = (ops h).empty) := by
      constructor
      · rintro (⟨bad, _⟩ | ⟨B, g, q⟩)
        · exact (bad t).elim
        · exact u B g ▸ q
      · exact fun q => .inr ⟨A, f, q⟩
    by_cases b : A = (ops h).empty
    · subst A
      refine ⟨_, (same _).2 (.inr ⟨rfl, rfl⟩), fun y hy => ?_⟩
      exact ((same y).1 hy).elim (fun z => ((ops h).empty_spec y z).elim) And.right
    · obtain ⟨x, hx⟩ : ∃ x, Mem x A := by
        by_contra! no
        exact b (obj_ext fun z => iff_of_false (no z) ((ops h).empty_spec z))
      refine ⟨x, (same _).2 (.inl hx), fun y hy => ?_⟩
      have hy' := ((same y).1 hy).resolve_right (fun bad => b bad.1)
      exact e.single i y x ((v.exact_union _ _).2 ⟨s, A, f, hy'⟩)
        ((v.exact_union _ _).2 ⟨s, A, f, hx⟩)
  · refine ⟨_, .inl ⟨t, rfl⟩, ?_⟩
    rintro _ (⟨_, rfl⟩ | ⟨A, f, _⟩)
    · rfl
    · exact (t (v.domain i s A f)).elim

def Expand (h : IsSuccLimit β) (F : Obj β → Obj β → Obj β → Prop) (k x : Obj β) : Prop :=
  Cut (projectum β) k ∧ ∃ i s, Decode k i s ∧ Read h F i s x

theorem expand_native (h : IsSuccLimit β) (v : Approximates E F) :
    Native2 Mem (Expand h F) := by
  have t := @Term.coord (Obj β) 2
  have i := Term.last (v := coords (α := Obj β) 2)
  exact (SigmaOne.matrix (Bounded.cut h (projectum_le h) (t 0))).conj
    (((native_decode h).apply (t 0).lift.lift i.lift .last).conj
      ((read_native h v).apply i.lift .last (t 1).lift.lift)).ex.ex

theorem total (h : IsSuccLimit β) (hc : sigmaOneCof β ≤ projectum β) :
    ∃ G : Obj β → Obj β → Prop, Native2 Mem G ∧ ListsLevel (projectum β) G ∧
      TotalOn (projectum β) G := by
  obtain ⟨E, n, e⟩ := names h
  obtain ⟨F, v⟩ := native_stages h n
  have single : ∀ k x y, Expand h F k x → Expand h F k y → x = y := by
    rintro k x y ⟨_, i, s, d, r⟩ ⟨_, j, t, d', r'⟩
    obtain ⟨rfl, rfl⟩ := split_unique d d'
    exact (read_unique h v e i s).unique r r'
  refine ⟨_, expand_native h v, ⟨fun _ _ t => t.1, single, ?_⟩, ?_⟩
  · intro x
    obtain ⟨i, t⟩ := e.onto x
    obtain ⟨s, A, f, hx⟩ := (v.exact_union _ _).1 t
    have sc : Cut (projectum β) s :=
      toZFSet_subset_toZFSet_iff.2 hc (v.domain _ _ _ f)
    obtain ⟨k, hk, d⟩ := join h (e.domain _ _ t) sc
    exact ⟨k, hk, i, s, d, .inr ⟨A, f, .inl hx⟩⟩
  · intro k hk
    obtain ⟨i, s, _, _, d⟩ := split h hk
    obtain ⟨x, r, _⟩ := read_unique h v e i s
    exact ⟨x, ⟨hk, i, s, d, r⟩, fun _ g => single _ _ _ g ⟨hk, i, s, d, r⟩⟩

end Names
end OrdinalRecursion
