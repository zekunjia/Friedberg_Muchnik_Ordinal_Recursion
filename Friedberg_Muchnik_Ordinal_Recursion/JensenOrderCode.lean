module

public import Friedberg_Muchnik_Ordinal_Recursion.JensenAuxiliary

namespace OrdinalRecursion.OrderCode

@[expose] public section

universe u

open ZFSet RudExpr

variable {n : ℕ} {R x y z : ZFSet.{u}} {v : Fin n → ZFSet.{u}}

def carrierCode : RudExpr 1 :=
  .overPairs (.var 0) (.ifEq (.var 1) (.var 0) (.sing (.var 1)))

noncomputable def carrier (R : ZFSet.{u}) : ZFSet.{u} := carrierCode.run R

@[simp] theorem mem_carrier : x ∈ carrier R ↔ ZFSet.pair x x ∈ R := by
  simp only [carrier, run, carrierCode, mem_overPairs, mem_ifEq, eval_sing, mem_singleton]
  constructor
  · rintro ⟨a, b, h, he, hx⟩
    change a = b at he
    change x = a at hx
    subst b a
    exact h
  · exact fun h => ⟨x, x, h, rfl, rfl⟩

def app (op : RudExpr 2) (a b : RudExpr n) : RudExpr n := .comp op ![a, b]

theorem eval_app {op : RudExpr 2} {a b : RudExpr n} :
    (app op a b).eval v = op.eval ![a.eval v, b.eval v] :=
  Auxiliary.binary_comp _ _ _ _

def product (a b : RudExpr n) : RudExpr n :=
  .bUnion a (.bUnion b.lift (.sing (.orderedPair (.var 1) (.var 0))))

theorem mem_product {a b : RudExpr n} :
    ZFSet.pair x y ∈ (product a b).eval v ↔ x ∈ a.eval v ∧ y ∈ b.eval v := by
  simp only [product, mem_eval_bUnion, eval_lift, eval_sing, mem_singleton,
    eval_orderedPair, pair_inj]
  constructor
  · rintro ⟨i, hi, j, hj, rfl, rfl⟩
    exact ⟨hi, hj⟩
  · exact fun h => ⟨x, h.1, y, h.2, rfl, rfl⟩

def appendTop : RudExpr 1 :=
  .join (.var 0) (product (.join carrierCode carrierCode.sing) carrierCode.sing)

theorem mem_appendTop :
    ZFSet.pair x y ∈ appendTop.run R ↔
      ZFSet.pair x y ∈ R ∨ (x ∈ carrier R ∨ x = carrier R) ∧ y = carrier R := by
  rw [run, appendTop, eval_join, mem_union, mem_product, eval_join, mem_union,
    eval_sing, mem_singleton, mem_singleton]
  rfl

def imageCode (op : RudExpr 2) : RudExpr 1 :=
  .bUnion (.var 0) (.bUnion (.var 1) (.sing (app op (.var 1) (.var 0))))

theorem mem_imageCode {op : RudExpr 2} :
    x ∈ (imageCode op).run R ↔ ∃ i ∈ R, ∃ j ∈ R, x = op.eval ![i, j] := by
  simp only [run, imageCode, mem_eval_bUnion, eval_sing, mem_singleton, eval_app]
  rfl

def freshCode (op : RudExpr 2) : RudExpr 1 :=
  .diff ((imageCode op).after carrierCode) carrierCode

noncomputable def fresh (op : RudExpr 2) (R : ZFSet.{u}) := (freshCode op).run R

theorem mem_fresh {op : RudExpr 2} :
    x ∈ fresh op R ↔ (∃ i ∈ carrier R, ∃ j ∈ carrier R, x = op.eval ![i, j]) ∧
      x ∉ carrier R := by
  rw [fresh, run, freshCode, eval, mem_sdiff, eval_after]
  exact and_congr mem_imageCode Iff.rfl

def Lex (R i j k l : ZFSet.{u}) : Prop :=
  ZFSet.pair i k ∈ R ∧ (i = k → ZFSet.pair j l ∈ R)

def unlessMem (x y a : RudExpr n) : RudExpr n := .diff a (.ifMem x y a)

theorem mem_unlessMem {a b c : RudExpr n} :
    z ∈ (unlessMem a b c).eval v ↔ a.eval v ∉ b.eval v ∧ z ∈ c.eval v := by
  rw [unlessMem, eval, mem_sdiff, mem_ifMem]
  tauto

def reject (op : RudExpr 2) (r i j k l y : RudExpr n) : RudExpr n :=
  .ifEq (app op k l) y
    (.join (unlessMem (.orderedPair i k) r y.sing)
      (.ifEq i k (unlessMem (.orderedPair j l) r y.sing)))

theorem mem_reject {op : RudExpr 2} {r i j k l y : RudExpr n} :
    z ∈ (reject op r i j k l y).eval v ↔
      op.eval ![k.eval v, l.eval v] = y.eval v ∧
        ¬ Lex (r.eval v) (i.eval v) (j.eval v) (k.eval v) (l.eval v) ∧ z = y.eval v := by
  simp only [reject, mem_ifEq, eval_app, eval_join, mem_union, mem_unlessMem,
    eval_orderedPair, eval_sing, mem_singleton, Lex]
  tauto

def rejects (op : RudExpr 2) (r d i j y : RudExpr n) : RudExpr n :=
  .bUnion d (.bUnion d.lift
    (reject op r.lift.lift i.lift.lift j.lift.lift (.var 1) (.var 0) y.lift.lift))

theorem no_rejects {op : RudExpr 2} {r d i j y : RudExpr n} :
    (rejects op r d i j y).eval v = ∅ ↔
      ∀ k ∈ d.eval v, ∀ l ∈ d.eval v, op.eval ![k, l] = y.eval v →
        Lex (r.eval v) (i.eval v) (j.eval v) k l := by
  rw [eq_empty]
  simp only [rejects, mem_eval_bUnion, eval_lift, mem_reject]
  constructor
  · intro h k hk l hl he
    by_contra hn
    exact h _ ⟨k, hk, l, hl, he, hn, rfl⟩
  · rintro h _ ⟨k, hk, l, hl, he, hn, _⟩
    exact hn (h k hk l hl he)

def Describes (op : RudExpr 2) (R x y : ZFSet.{u}) : Prop :=
  ∃ i ∈ carrier R, ∃ j ∈ carrier R, x = op.eval ![i, j] ∧
    ∀ k ∈ carrier R, ∀ l ∈ carrier R, op.eval ![k, l] = y → Lex R i j k l

def orderedImage (op : RudExpr 2) : RudExpr 1 :=
  let d := carrierCode
  let t := freshCode op
  let a : RudExpr 4 := app op (.var 2) (.var 1)
  .bUnion d (.bUnion d.lift (.bUnion t.lift.lift
    (.ifMem a t.lift.lift.lift
      (.ifEmpty (rejects op (.var 3) d.lift.lift.lift (.var 2) (.var 1) (.var 0))
        (.sing (.orderedPair a (.var 0)))))))

theorem mem_orderedImage {op : RudExpr 2} :
    ZFSet.pair x y ∈ (orderedImage op).run R ↔
      x ∈ fresh op R ∧ y ∈ fresh op R ∧ Describes op R x y := by
  simp only [run, orderedImage, mem_eval_bUnion, eval_lift, mem_ifMem, mem_ifEmpty,
    no_rejects, eval_sing, mem_singleton, eval_orderedPair, pair_inj, eval_app]
  constructor
  · rintro ⟨i, hi, j, hj, b, hb, ha, h, rfl, rfl⟩
    exact ⟨ha, hb, i, hi, j, hj, rfl, h⟩
  · rintro ⟨hx, hy, i, hi, j, hj, rfl, h⟩
    exact ⟨i, hi, j, hj, y, hy, hx, h, rfl, rfl⟩

def appendImage (op : RudExpr 2) : RudExpr 1 :=
  .join (.var 0) (.join (product carrierCode (freshCode op)) (orderedImage op))

theorem mem_appendImage {op : RudExpr 2} :
    ZFSet.pair x y ∈ (appendImage op).run R ↔ ZFSet.pair x y ∈ R ∨
      x ∈ carrier R ∧ y ∈ fresh op R ∨
      x ∈ fresh op R ∧ y ∈ fresh op R ∧ Describes op R x y := by
  rw [run, appendImage, eval_join, mem_union, eval_join, mem_union, mem_product]
  exact or_congr Iff.rfl (or_congr Iff.rfl mem_orderedImage)

end

end OrdinalRecursion.OrderCode
