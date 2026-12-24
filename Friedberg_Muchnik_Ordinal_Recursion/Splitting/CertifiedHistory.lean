module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.OmegaRun
public import Friedberg_Muchnik_Ordinal_Recursion.High.Objects

@[expose] public section

namespace OrdinalRecursion.Splitting.OmegaRun

open Ordinal Order Decision NativeRun High

universe u
variable {β : Ordinal.{u}} {A : ObjRel3 β} {D H F x y z : Obj β}

def boundCode : RudExpr 1 := .union₀ (.union₀ (.var 0))

noncomputable def bound (H : Obj β) := boundCode.evalObj ![H]

theorem bound_contains (p : RowAt H x y) : Mem y (bound H) := by
  unfold bound boundCode Mem
  simp only [RudExpr.evalObj, RudExpr.eval_union₀, RudExpr.eval_union₀]
  exact (RudExpr.pair_components (a := x.val) (b := y.val) (r := H.val) p).2

def Table (D H B : Obj β) :=
  RelationOn D B H ∧ (∀ x, Mem x D → ∃ y, Mem y B ∧ RowAt H x y) ∧
    ∀ x, Mem x D → ∀ y, Mem y B → ∀ z, Mem z B → RowAt H x y → RowAt H x z → y = z

theorem table_bounded {Γ : Type (u+1)} {v : Scope Γ (Obj β)} {d r b : Γ → Obj β}
    (u : Term v d) (a : Term v r) (t : Term v b) :
    Bounded Mem v (fun w => Table (d w) (r w) (b w)) := by
  have x := Term.last (v := v)
  have y := Term.last (v := Bind v)
  have z := Term.last (v := Bind (Bind v))
  have r₁ := Bounded.rowAt a.lift.lift.lift x.lift.lift y.lift
  have r₂ := Bounded.rowAt a.lift.lift.lift x.lift.lift z
  exact (bounded_relationOn u t a).conj
    ((Bounded.ball u (t.lift.simple.bex (Bounded.rowAt a.lift.lift x.lift y))).conj
      (.ball u (.ball t.lift (.ball t.lift.lift (r₁.implies (r₂.implies (.eq y.lift z)))))))

theorem history_iff :
    History A D H ↔ Cut ω D ∧ Table D H (bound H) ∧
      ¬ ∃ i w, RowAt H i w ∧ ¬ A i (cut i H) w := by
  constructor
  · intro k
    refine ⟨k.2.1, ⟨?_, ?_, fun _ _ _ _ _ _ => k.1.unique⟩, ?_⟩
    · obtain ⟨_, b, _⟩ := k.1
      intro z hz
      obtain ⟨x, hx, y, _, rfl⟩ := b z hz
      exact ⟨x, hx, y, bound_contains hz, rfl⟩
    · intro i m
      obtain ⟨y, r, _⟩ := k.2.2 i m
      exact ⟨y, bound_contains r, r⟩
    · rintro ⟨i, w, r, no⟩
      obtain ⟨y, t, p⟩ := k.2.2 i (k.1.domain r)
      exact no (k.1.unique t r ▸ p)
  · rintro ⟨d, ⟨b, t, u⟩, k⟩
    refine ⟨⟨_, b, u⟩, d, fun i m => ?_⟩
    obtain ⟨y, _, r⟩ := t i m
    exact ⟨_, r, Classical.byContradiction fun no => k ⟨i, y, r, no⟩⟩

theorem history_rejection (h : IsSuccLimit β) (n : Native3 Mem (fun i H y => ¬ A i H y)) :
    Native2 Mem (fun i H => ¬ History A i H) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have c := @Term.coord (Obj β) 2
  have x := Term.last (v := coords (α := Obj β) 2)
  have y := Term.last (v := Bind (coords (α := Obj β) 2))
  have a : SigmaOne Mem (Bind (Bind (coords 2)))
      (fun w => ¬ A w.1.2 (cut w.1.2 (w.1.1 1)) w.2) := by
    refine SigmaOne.subst_simple n (f := fun w : ((Fin 2 → Obj β) × Obj β) × Obj β =>
        ![w.1.2, cut w.1.2 (w.1.1 1), w.2]) ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.cases x.lift.simple (fun k => ?_) i
    refine Fin.cases (simple_cut x.lift.simple (c 1).lift.lift.simple) (fun m => ?_) k
    exact Fin.cases y.simple (fun o => Fin.elim0 o) m
  have u := ((SigmaOne.matrix (Bounded.rowAt (c 1).lift.lift x.lift y)).conj a).ex.ex
  have d := Bounded.cut h (omega0_le_of_isSuccLimit h) (c 0)
  have b := x.simple.eq (unary boundCode (c 1).lift.simple)
  have k := b.conj (table_bounded (c 0).lift (c 1).lift x).neg
  apply ((SigmaOne.matrix d.neg).disj (((SigmaOne.matrix k).ex).disj u)).congr
  intro w
  simp only [history_iff, not_and_or, not_not, exists_eq_left, bound]

theorem History.coherent (t : ∀ i H, History A i H → ∃! y, A i H y)
    (v : History A D H) (w : History A x F) (m : Mem x D) : cut x H = F :=
  (v.restrict m).unique t w

theorem History.agree (t : ∀ i H, History A i H → ∃! y, A i H y)
    (v : History A D H) (w : History A x F) (m : Mem x D) (a : Mem y x) :
    RowAt H y z ↔ RowAt F y z := by
  rw [← v.coherent t w m, cut_row, and_iff_right a]

theorem History.row (v : History A D H) (m : Mem x D) (r : RowAt H x y) :
    A x (cut x H) y := by
  obtain ⟨w, q, a⟩ := v.2.2 _ m
  exact v.1.unique q r ▸ a

end OrdinalRecursion.Splitting.OmegaRun
