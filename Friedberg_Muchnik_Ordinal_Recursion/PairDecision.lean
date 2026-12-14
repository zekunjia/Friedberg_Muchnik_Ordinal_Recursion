module

public import Friedberg_Muchnik_Ordinal_Recursion.PairCarrierFunctions
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Decision

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β α γ i : Ordinal.{u}} {D C H F x y z : Obj β}

def cutCode : RudExpr 2 :=
  .overPairs (.var 0) (.ifMem (.var 1) (.var 3) (.sing (.orderedPair (.var 1) (.var 0))))

noncomputable def cut (D H : Obj β) : Obj β := cutCode.evalObj ![H, D]

theorem mem_cut : Mem z (cut D H) ↔
    ∃ x, Mem x D ∧ ∃ y, RowAt H x y ∧ z = orderedObj x y := by
  unfold Mem cut
  simp only [RudExpr.evalObj, cutCode, RudExpr.mem_overPairs, RudExpr.mem_ifMem,
    RudExpr.eval_sing, mem_singleton, RudExpr.eval_orderedPair]
  change (∃ a b, ZFSet.pair a b ∈ H.val ∧ a ∈ D.val ∧ z.val = ZFSet.pair a b) ↔ _
  constructor
  · rintro ⟨a, b, e, ha, he⟩
    have hb : b ∈ S β := by
      have h₁ := (S_transitive β).mem_trans e H.property
      have h₂ : ({a, b} : ZFSet) ∈ ZFSet.pair a b := mem_pair.mpr (.inr rfl)
      exact (S_transitive β).mem_trans (mem_pair.mpr (.inr rfl)) ((S_transitive β).mem_trans h₂ h₁)
    refine ⟨objOfMem (y := D) ha, ha, ⟨b, hb⟩, ?_, Subtype.ext ?_⟩
    · unfold RowAt Mem
      rw [orderedObj_val]
      exact e
    · rw [orderedObj_val]
      exact he
  · rintro ⟨a, ha, b, e, rfl⟩
    unfold RowAt Mem at e
    rw [orderedObj_val] at e ⊢
    exact ⟨a.val, b.val, e, ha, rfl⟩

theorem ordered_eq {a b : Obj β} :
    orderedObj x y = orderedObj a b ↔ x = a ∧ y = b := by
  rw [← Subtype.val_inj, orderedObj_val, orderedObj_val, pair_inj, Subtype.val_inj, Subtype.val_inj]

theorem cut_row : RowAt (cut D H) x y ↔ Mem x D ∧ RowAt H x y := by
  unfold RowAt
  rw [mem_cut]
  constructor
  · rintro ⟨a, ha, b, e, he⟩
    obtain ⟨rfl, rfl⟩ := ordered_eq.mp he
    exact ⟨ha, e⟩
  · exact fun t => ⟨x, t.1, y, t.2, rfl⟩

theorem cut_eq (he : ∀ x, Mem x D → ∀ y, RowAt H x y ↔ RowAt F x y) :
    cut D H = cut D F := by
  apply obj_ext
  intro z
  rw [mem_cut, mem_cut]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  exact exists_congr fun y => and_congr_left' (he x hx y)

def tableCode : RudExpr 2 := .bUnion (.var 0)
  (.sing (.orderedPair (.var 0) (.comp cutCode ![.var 2, .var 0])))

noncomputable def table (D H : Obj β) : Obj β := tableCode.evalObj ![D, H]

theorem mem_table : Mem z (table D H) ↔ ∃ x, Mem x D ∧ z = orderedObj x (cut x H) := by
  unfold Mem table
  simp only [RudExpr.evalObj, tableCode, RudExpr.mem_eval_bUnion, RudExpr.eval_sing,
    mem_singleton, RudExpr.eval_orderedPair]
  have eq (x : Obj β) :
      (.comp cutCode ![.var 2, .var 0] : RudExpr 3).eval
        (Fin.cons x.val (fun i => (![D, H] i).val)) = (cut x H).val := by
    apply congrArg cutCode.eval
    funext i
    fin_cases i <;> rfl
  constructor
  · rintro ⟨a, ha, e⟩
    let x := objOfMem (y := D) ha
    refine ⟨x, ha, Subtype.ext ?_⟩
    rw [orderedObj_val, ← eq x]
    exact e
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, hx, (orderedObj_val _ _).trans
      (congrArg (ZFSet.pair x.val) (eq x).symm)⟩

theorem table_row : RowAt (table D H) x y ↔ Mem x D ∧ y = cut x H := by
  rw [RowAt, mem_table]
  constructor
  · rintro ⟨a, ha, e⟩
    obtain ⟨rfl, he⟩ := ordered_eq.mp e
    exact ⟨ha, he⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl⟩

section Formulas

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {d c r t p q : Γ → Obj β}

theorem simple_cut (hd : Simple v d) (hr : Simple v r) :
    Simple v (fun w => cut (d w) (r w)) := by
  apply cutCode.simple (a := fun w => ![r w, d w])
  intro i
  fin_cases i
  · exact hr
  · exact hd

theorem simple_table (hd : Simple v d) (hr : Simple v r) :
    Simple v (fun w => table (d w) (r w)) := by
  apply tableCode.simple (a := fun w => ![d w, r w])
  intro i
  fin_cases i
  · exact hd
  · exact hr

def Clean (D C H : Obj β) : Prop :=
  ∀ z, Mem z H → ∃ x, Mem x D ∧ ∃ y, Mem y C ∧ z = orderedObj x y

def Solves (A : Obj β → Obj β → Obj β → Prop) (D C H : Obj β) : Prop :=
  Clean D C H ∧ ∀ x, Mem x D → ∀ y, Mem y C → (RowAt H x y ↔ A x (cut x H) y)

def LocalRule (A : Obj β → Obj β → Obj β → Prop) : Prop :=
  Bounded Mem (coords 3) (fun w => A (w 0) (w 1) (w 2))

theorem LocalRule.apply {A : Obj β → Obj β → Obj β → Prop} (a : LocalRule A)
    (hp : Simple v p) (ht : Simple v t) (hq : Simple v q) :
    Bounded Mem v (fun w => A (p w) (t w) (q w)) := by
  refine Bounded.subst_simple a (f := fun w => ![p w, t w, q w]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hp
  · exact ht
  · exact hq

theorem bounded_clean (hd : Term v d) (hc : Term v c) (hr : Term v r) :
    Bounded Mem v (fun w => Clean (d w) (c w) (r w)) := by
  have z := Term.last (v := v)
  have x := Term.last (v := Bind v)
  exact .ball hr (hd.lift.simple.bex (hc.lift.lift.simple.bex
    (z.lift.lift.simple.eq (x.lift.simple_pair .last))))

theorem bounded_solves {A : Γ → Obj β → Obj β → Obj β → Prop}
    (hd : Term v d) (hc : Term v c) (hr : Term v r)
    (ha : Bounded Mem (Bind (Bind v))
      (fun w => A w.1.1 w.1.2 (cut w.1.2 (r w.1.1)) w.2)) :
    Bounded Mem v (fun w => Solves (A w) (d w) (c w) (r w)) := by
  have x := Term.last (v := v)
  exact (bounded_clean hd hc hr).conj (.ball hd (.ball hc.lift
    (Pairing.bounded_equiv (Bounded.rowAt hr.lift.lift x.lift .last) ha)))

theorem LocalRule.bounded_solves {A : Obj β → Obj β → Obj β → Prop} (a : LocalRule A)
    (hd : Term v d) (hc : Term v c) (hr : Term v r) :
    Bounded Mem v (fun w => Solves A (d w) (c w) (r w)) := by
  have x := Term.last (v := v)
  exact Decision.bounded_solves (A := fun _ => A) hd hc hr
    (a.apply x.lift.simple (simple_cut x.lift.simple hr.lift.lift.simple) Term.last.simple)

end Formulas

variable {A : Obj β → Obj β → Obj β → Prop}

theorem Clean.row (hc : Clean D C H) (he : RowAt H x y) : Mem x D ∧ Mem y C := by
  obtain ⟨a, ha, b, hb, eq⟩ := hc _ he
  obtain ⟨rfl, rfl⟩ := ordered_eq.mp eq
  exact ⟨ha, hb⟩

theorem Clean.cut_eq (hc : Clean D C H) : cut D H = H := by
  apply obj_ext
  intro z
  rw [mem_cut]
  constructor
  · rintro ⟨_, _, _, he, rfl⟩
    exact he
  · intro hz
    obtain ⟨a, ha, b, _, rfl⟩ := hc _ hz
    exact ⟨a, ha, b, hz, rfl⟩

theorem Solves.row (v : Solves A D C H) (hx : Mem x D) :
    RowAt H x y ↔ Mem y C ∧ A x (cut x H) y :=
  ⟨fun he => ⟨(v.1.row he).2, (v.2 x hx y (v.1.row he).2).mp he⟩,
    fun t => (v.2 x hx y t.1).mpr t.2⟩

theorem Solves.agree (h : IsSuccLimit β) (ha : α < β) (hg : γ < β)
    (v : Solves A (point h ha) C H) (w : Solves A (point h hg) C F)
    (hi : i < α) (hj : i < γ) :
    ∀ y, RowAt H (point h (hi.trans ha)) y ↔ RowAt F (point h (hi.trans ha)) y := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro y
    let x := point h (hi.trans ha)
    have eq : cut x H = cut x F := by
      apply Decision.cut_eq
      intro z hz
      obtain ⟨j, lt, rfl⟩ := (cut_iff h (hi.trans ha).le z).mp hz
      exact ih j lt (lt.trans hi) (lt.trans hj)
    rw [v.row ((point_mem h _ _).mpr hi), w.row ((point_mem h _ _).mpr hj)]
    exact and_congr_right fun _ => iff_of_eq (congrArg (fun R => A x R y) eq)

theorem Solves.unique (h : IsSuccLimit β) (ha : α < β)
    (v : Solves A (point h ha) C H) (w : Solves A (point h ha) C F) : H = F := by
  rw [← v.1.cut_eq, ← w.1.cut_eq]
  apply Decision.cut_eq
  intro x hx
  obtain ⟨i, hi, rfl⟩ := (cut_iff h ha.le x).mp hx
  exact v.agree h ha ha w hi hi

end

end OrdinalRecursion.Decision
