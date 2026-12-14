module

public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.ShortTables

@[expose] public section

namespace OrdinalRecursion
open Order Ordinal ZFSet Decision TableCheck

universe u
variable {β : Ordinal.{u}} {A : Obj β → Obj β → Obj β → Prop}
  {H F d p x k : Obj β}

structure NameRule (A : Obj β → Obj β → Obj β → Prop) : Prop where
  rejection : Native3 Mem (fun i G y => ¬ A i G y)
  single : ∀ i G x y, A i G x → A i G y → x = y
  below : ∀ i G y, A i G y → Cut (projectum β) y

namespace NameRule

def Pass (A : Obj β → Obj β → Obj β → Prop) (p d H : Obj β) : Prop :=
  (RelationOn d p H ∧ Covered d p H) ∧ ∀ x k, RowAt H x k → A x (cut x H) k

def At (A : Obj β → Obj β → Obj β → Prop) (p x k : Obj β) : Prop :=
  Cut (kappa β) x ∧ ∃ H, Pass A p x H ∧ A x H k

theorem pass_bad (h : IsSuccLimit β) (a : NameRule A) (p : Obj β) :
    Native2 Mem (fun d H => ¬ Pass A p d H) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have t := @Term.coord (Obj β) 2
  have x := Term.last (v := coords (α := Obj β) 2)
  have clean := (bounded_relationOn (t 0) (.param p) (t 1)).conj
    (covered_bounded (t 0) (.param p) (t 1))
  have rule : SigmaOne Mem (Bind (Bind (coords 2)))
      (fun w => ¬ A w.1.2 (cut w.1.2 (w.1.1 1)) w.2) := by
    refine SigmaOne.subst_simple a.rejection
      (f := fun w : ((Fin 2 → Obj β) × Obj β) × Obj β =>
        ![w.1.2, cut w.1.2 (w.1.1 1), w.2]) ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.cases x.lift.simple (fun j => ?_) i
    refine Fin.cases (simple_cut x.lift.simple (t 1).lift.lift.simple) (fun k => ?_) j
    exact Fin.cases Term.last.simple (fun o => Fin.elim0 o) k
  have row := Bounded.rowAt (t 1).lift.lift x.lift .last
  refine ((SigmaOne.matrix clean.neg).disj ((SigmaOne.matrix row).conj rule).ex.ex).congr ?_
  intro w
  simp only [Pass, not_and_or, not_forall, exists_prop]

theorem pass_strict (h : IsSuccLimit β) (a : NameRule A) (p : Obj β) :
    StrictGraph Mem (Pass A p) :=
  (SigmaTwo.rejection (a.pass_bad h p)).congr fun _ => not_not

theorem at_strict (h : IsSuccLimit β) (a : NameRule A) (p : Obj β) :
    StrictGraph Mem (At A p) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have t := @Term.coord (Obj β) 2
  have ok := (a.pass_strict h p).apply (t 0).lift .last
  have rule := a.rejection.apply (t 0).lift .last (t 1).lift
  have hd := Bounded.cut h ((kappa_spec h).1.trans (projectum_le h)) (t 0)
  refine ((SigmaOne.strict (.matrix hd)).conj (ok.conj (SigmaTwo.rejection rule)).ex).congr ?_
  intro w
  simp only [At, not_not]

theorem Pass.solves (a : NameRule A) (v : Pass A p d H) : Solves A d p H := by
  refine ⟨v.1.1, ?_⟩
  intro x hx y _
  refine ⟨v.2 x y, ?_⟩
  intro ay
  obtain ⟨z, _, hz⟩ := v.1.2 x hx
  exact a.single _ _ z y (v.2 x z hz) ay ▸ hz

theorem Pass.restrict (v : Pass A p d H) (hx : x.val ⊆ d.val)
    (tr : x.val.IsTransitive) : Pass A p x (cut x H) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨i, hi, y, r, eq⟩ := mem_cut.1 hz
    exact ⟨i, hi, y, (v.1.1.row r).2, eq⟩
  · intro i hi
    obtain ⟨y, hy, r⟩ := v.1.2 i (hx hi)
    exact ⟨y, hy, cut_row.2 ⟨hi, r⟩⟩
  · intro i y r
    obtain ⟨hi, m⟩ := cut_row.1 r
    have eq : cut i (cut x H) = cut i H :=
      Decision.cut_eq fun j hj _ => cut_row.trans (and_iff_right (tr.mem_trans hj hi))
    rw [eq]
    exact v.2 _ _ m

theorem Pass.at_row (h : IsSuccLimit β) {δ : Ordinal.{u}} (b : δ ≤ kappa β)
    (hd : δ < β) (v : Pass A p (point h hd) H) (r : RowAt H x k) : At A p x k := by
  have m := (v.1.1.row r).1
  obtain ⟨i, hi, rfl⟩ := (cut_iff h hd.le x).mp m
  exact ⟨(cut_point h _).2 (hi.trans_le b), cut _ H,
    v.restrict (toZFSet_subset_toZFSet_iff.2 hi.le) (isOrdinal_toZFSet i).isTransitive,
    v.2 _ _ r⟩

theorem at_single (h : IsSuccLimit β) (a : NameRule A)
    {y : Obj β} (s : At A p x k) (t : At A p x y) : k = y := by
  obtain ⟨c, H, v, m⟩ := s
  obtain ⟨_, F, u, n⟩ := t
  obtain ⟨i, hi, rfl⟩ := (cut_iff h ((kappa_spec h).1.trans (projectum_le h)) x).1 c
  have eq := (v.solves a).unique h _ (u.solves a)
  subst F
  exact a.single _ _ _ _ m n

theorem Pass.exact (h : IsSuccLimit β) (a : NameRule A) {δ : Ordinal.{u}} (b : δ ≤ kappa β)
    (hd : δ < β) (v : Pass A p (point h hd) H) (x k : Obj β) :
    RowAt H x k ↔ Cut δ x ∧ At A p x k := by
  refine ⟨fun r => ⟨(v.1.1.row r).1, v.at_row h b hd r⟩, ?_⟩
  rintro ⟨hx, g⟩
  obtain ⟨y, _, hy⟩ := v.1.2 _ hx
  exact a.at_single h (v.at_row h b hd hy) g ▸ hy

theorem reached (h : IsSuccLimit β) (l : CofBelow β) (a : NameRule A)
    {δ : Ordinal.{u}} (hd : δ < kappa β) :
    (∃! H, Pass A (point h (l.proper h)) (point h ((short_cut h hd).trans_le (projectum_le h))) H)
      ↔ ∀ x, Cut δ x → ∃ k, At A (point h (l.proper h)) x k := by
  let p := point h (l.proper h)
  have b := (short_cut h hd).trans_le (projectum_le h)
  constructor
  · rintro ⟨G, v, _⟩ x hx
    obtain ⟨k, _, hk⟩ := v.1.2 x hx
    exact ⟨k, v.at_row h hd.le b hk⟩
  · intro all
    let P := fun x k => Cut δ x ∧ At A p x k
    have tot : TotalOn δ P := by
      intro x hx
      obtain ⟨k, hk⟩ := all _ hx
      exact ⟨k, ⟨hx, hk⟩, fun _ t => a.at_single h t.2 hk⟩
    have cod : ∀ x y, P x y → Cut (projectum β) y := by
      rintro x y ⟨_, _, F, _, t⟩
      exact a.below x F y t
    let : Nonempty (Obj β) := ⟨(ops h).empty⟩
    have g : StrictGraph Mem P :=
      (SigmaOne.strict (.matrix (Bounded.cut h b.le (@Term.coord (Obj β) 2 0)))).conj
        (a.at_strict h p)
    obtain ⟨f, m, eq⟩ := graph_of_total h b.le (projectum_le h) (fun _ _ v => v.1) cod tot
    have s : StrictMap β δ (projectum β) f := ⟨b.le, projectum_le h, m, eq ▸ g⟩
    obtain ⟨G, c, r⟩ := (s.internal_short h l hd).table h
    rw [← eq] at r
    have good : Pass A p (point h b) G := by
      refine ⟨⟨c, ?_⟩, ?_⟩
      · intro i hi
        obtain ⟨y, hy, _⟩ := tot i hi
        exact ⟨y, cod i y hy, (r i y).2 hy⟩
      · intro x k row
        obtain ⟨hx, _, F, ok, step⟩ := (r x k).1 row
        obtain ⟨i, hi, rfl⟩ := (cut_iff h b.le x).1 hx
        have eq' : cut (point h (hi.trans b)) G = F := by
          refine Eq.trans (Decision.cut_eq ?_) ok.1.1.cut_eq
          intro z hz y
          rw [r, ok.exact h a (hi.trans hd).le (hi.trans b)]
          exact (and_iff_right (toZFSet_subset_toZFSet_iff.2 hi.le hz)).trans
            (and_iff_right (show Cut i z from hz)).symm
        rw [eq']
        exact step
    exact ⟨G, good, fun _ v => (v.solves a).unique h b (good.solves a)⟩

end NameRule
end OrdinalRecursion
