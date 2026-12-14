module

public import Friedberg_Muchnik_Ordinal_Recursion.Decision.Recursion

@[expose] public section

namespace OrdinalRecursion.OrderType

open Order Ordinal ZFSet Decision

universe u
variable {β : Ordinal.{u}} {X x y G p t : Obj β}

def Used (x G y : Obj β) : Prop := ∃ i, Mem i x ∧ RowAt G i y

def Rule (X x G y : Obj β) : Prop :=
  Mem x X ∧ (Mem y x ∨ y = x) ∧ ¬ Used x G y ∧ ∀ t, Mem t y → Used x G t

def Index (X x y : Obj β) : Prop :=
  ∃ d, Cut (projectum β) d ∧ ∃ H, H.val ∈ S (projectum β) ∧
    ∃ p : Obj β, p.val = (projectum β).toZFSet ∧ Solves (Rule X) d p H ∧ RowAt H x y

def LongEnough (X t : Obj β) : Prop :=
  ∀ y, Mem y t → ∃ x, Mem x X ∧ Index X x y

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {a b c d : Γ → Obj β}

theorem used_bounded (hx : Term v a) (hg : Simple v b) (hy : Term v c) :
    Bounded Mem v (fun w => Used (a w) (b w) (c w)) :=
  hx.simple.bex (((Term.last (v := v)).simple_pair hy.lift).mem hg.lift)

theorem rule_bounded (hx : Term v a) (hi : Term v b) (hg : Simple v c) (hy : Term v d) :
    Bounded Mem v (fun w => Rule (a w) (b w) (c w) (d w)) :=
  .conj (.mem hi hx) <| .conj ((Bounded.mem hy hi).disj (.eq hy hi)) <|
    .conj (used_bounded hi hg hy).neg (.ball hy (used_bounded hi.lift hg.lift .last))

theorem bounded_index (h : IsSuccLimit β) (l : CofBelow β)
    (hX : Term v a) (hx : Term v b) (hy : Term v c) :
    Bounded Mem v (fun w => Index (a w) (b w) (c w)) := by
  let p := point h (l.proper h)
  let s : Obj β := ⟨S (projectum β), by
    rw [← C_eq_S (projectum_limit h)]
    exact (C_mem_S h).2 (l.proper h)⟩
  have i := Term.last (v := v)
  have H := Term.last (v := Bind v)
  have x := Term.last (v := Bind (Bind v))
  have body := rule_bounded hX.lift.lift.lift.lift x.lift
    (simple_cut x.lift.simple H.lift.lift.simple) Term.last
  have g := bounded_solves (A := fun w => Rule (a w.1.1)) i.lift (.param p) H body
  have r := Bounded.rowAt H hx.lift.lift hy.lift.lift
  refine ((Term.param p).simple.bex ((Term.param s).simple.bex (g.conj r))).congr ?_
  intro w
  constructor
  · rintro ⟨z, hz, F, hF, q, u⟩
    exact ⟨z, hz, F, hF, p, rfl, q, u⟩
  · rintro ⟨z, hz, F, hF, t, et, q, u⟩
    have eq : t = p := Subtype.ext et
    subst t
    exact ⟨z, hz, F, hF, q, u⟩

theorem bounded_longEnough (h : IsSuccLimit β) (l : CofBelow β) (hX : Term v a) (ht : Term v b) :
    Bounded Mem v (fun w => LongEnough (a w) (b w)) :=
  .ball ht (hX.lift.simple.bex
    (bounded_index h l hX.lift.lift .last (Term.last (v := v)).lift))

end

theorem rule_local (X : Obj β) : LocalRule (Rule X) :=
  rule_bounded (.param X) (.coord 0) (Term.coord 1).simple (.coord 2)

theorem small (p X : Obj β) : SmallRows p (Rule X) := by
  intro δ hd
  refine ⟨δ, hd, ?_⟩
  rintro x hx _ y _ ⟨_, r|rfl, _⟩
  · exact (isOrdinal_toZFSet δ).isTransitive.mem_trans r hx
  · exact hx

theorem index_iff (h : IsSuccLimit β) (l : CofBelow β)
    (v : Solves (Rule X) (point h (l.proper h)) (point h (l.proper h)) G) :
    Index X x y ↔ RowAt G x y := by
  let p := point h (l.proper h)
  constructor
  · rintro ⟨d, hd, H, _, p', eq, u, r⟩
    have ep : p' = p := Subtype.ext eq
    subst p'
    obtain ⟨δ, hδ, rfl⟩ := (cut_iff h (projectum_le h) d).mp hd
    obtain ⟨i, hi, rfl⟩ := (cut_iff h (hδ.trans_le (projectum_le h)).le x).mp (u.1.row r).1
    exact (u.agree h _ _ v hi (hi.trans hδ) y).mp r
  · intro r
    obtain ⟨i, hi, rfl⟩ := (cut_iff h (projectum_le h) x).mp (v.1.row r).1
    have si := (projectum_limit h).succ_lt hi
    obtain ⟨H, u⟩ := (rule_local X).exists h l (small p X) si.le
    exact ⟨_, (cut_point h _).2 si, H, u.in_carrier h l (small p X) si, p, rfl, u,
      (v.agree h _ _ u hi (lt_succ _) y).mp r⟩

theorem inverse_table (h : IsSuccLimit β) (l : CofBelow β) (X : Obj β) :
    ∃ G, RelationOn (point h (l.proper h)) (point h (l.proper h)) G ∧
      ∀ x y, RowAt G x y ↔ Index X x y := by
  obtain ⟨G, g, _⟩ := (rule_local X).recursion h l (small (point h (l.proper h)) X)
  exact ⟨G, g.1, fun _ _ => (index_iff h l g).symm⟩

theorem index_eq (h : IsSuccLimit β) (l : CofBelow β) :
    Index X x y ↔ Cut (projectum β) x ∧ Cut (projectum β) y ∧
      Mem x X ∧ (Mem y x ∨ y = x) ∧
      (¬ ∃ i, Mem i x ∧ Index X i y) ∧ ∀ t, Mem t y → ∃ i, Mem i x ∧ Index X i t := by
  obtain ⟨G, g, _⟩ := (rule_local X).recursion h l (small (point h (l.proper h)) X)
  have used (z) : Used x (cut x G) z ↔ ∃ i, Mem i x ∧ Index X i z := by
    simp only [Used, cut_row, index_iff h l g, and_self_left]
  rw [index_iff h l g]
  constructor
  · intro r
    have hx := (g.1.row r).1
    obtain ⟨hy, hx', le, fresh, full⟩ := (g.row hx).mp r
    exact ⟨hx, hy, hx', le, mt (used y).2 fresh, fun _ ht => (used _).1 (full _ ht)⟩
  · rintro ⟨hx, hy, hx', le, fresh, full⟩
    exact (g.row hx).2 ⟨hy, hx', le, mt (used y).1 fresh, fun _ ht => (used _).2 (full _ ht)⟩

end OrdinalRecursion.OrderType
