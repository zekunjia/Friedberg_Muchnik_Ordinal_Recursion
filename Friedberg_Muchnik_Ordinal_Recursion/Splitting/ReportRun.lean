module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ReportStep
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Transfinite

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Report

open High Eval

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d e f : Γ → Obj β}
  {W A U m t x y z : Obj β}

open Decision Schedule Splitting.Priority

variable {h : IsSuccLimit β} {L : Ballot h} {ℓ : Obj β → Obj β} {J : HighDisplay h}
  {H P Q R B Y r j i n k s : Obj β}

structure Run (h : IsSuccLimit β) (W : Obj β) where
  J : HighDisplay h
  L : Ballot h
  complete : Complete L
  R : Obj β → Obj β → Prop
  ℓ : Obj β → Obj β
  H : StrictCofinalityIndex β → Obj β
  w : StrictCofinalityIndex β → Obj β
  lag : Delay h W ℓ
  cert : Transfinite.Certificates (Step J L W ℓ) R
  valid : ∀ n, R (obj h n) (H n)
  entry : ∀ n, RowAt (H (next h n)) (obj h n) (w n)

theorem run_exists (h : IsSuccLimit β) (pc : projectum β ≤ sigmaOneCof β)
    (J : HighDisplay h) (L : Ballot h) (c : Complete L) (W : Obj β) (l : Delay h W ℓ) :
    Nonempty (Run h W) := by
  obtain ⟨R, d⟩ := Transfinite.certified_direct h ((kappa_spec h).1.trans pc)
    (strict_step J L W l pc) (total J L W l)
  choose H valid using fun n => (d.total _ (obj_cut h n)).exists
  choose w z using fun n => d.rows _ _ _ (valid (next h n)) ((obj_mem h _ _).mpr (next_gt h n))
  exact ⟨J, L, c, R, ℓ, H, w, l, d, valid, z⟩

namespace Run

variable {h : IsSuccLimit β} {W : Obj β} (d : Run h W) {a b c k' : StrictCofinalityIndex β}

noncomputable def row (a : StrictCofinalityIndex β) := pair (obj h a) (d.w a)

@[simp] theorem time (a : StrictCofinalityIndex β) : fst (d.row a) = obj h a := fst_pair _ _
@[simp] theorem record (a : StrictCofinalityIndex β) : data (d.row a) = fst (d.w a) := by rw [data, row, snd_pair]

theorem at_time (a : StrictCofinalityIndex β) (v : d.R (obj h a) H) : H = d.H a := d.cert.unique v (d.valid a)

theorem prefix_eq (m : b ≤ a) : cut (obj h b) (d.H a) = d.H b := by
  rcases m.eq_or_lt with rfl | l
  · obtain ⟨_, v, _⟩ := d.cert.shape _ _ (d.valid b)
    exact v.cut_eq
  · exact d.cert.coherent (d.valid a) (d.valid b) ((obj_mem h _ _).mpr l)

theorem present (m : b < a) : Mem (d.row b) (d.H a) := by
  have z := d.entry b
  rw [← d.prefix_eq ((next_le h b a).mpr m), cut_row] at z
  exact z.2

theorem read (m : Mem z (d.H a)) : ∃ b < a, z = d.row b := by
  obtain ⟨_, v, _⟩ := d.cert.shape _ _ (d.valid a)
  obtain ⟨j, t, w, _, rfl⟩ := v z m
  obtain ⟨b, rfl⟩ := of_cut h ((obj_cut h a).of_mem t)
  have eq := d.cert.consistent (d.valid a) (d.valid (next h b)) (show RowAt _ _ _ from m) (d.entry b)
  exact ⟨b, (obj_mem h _ _).mp t, eq.symm ▸ rfl⟩

theorem step (a : StrictCofinalityIndex β) : Step d.J d.L W d.ℓ (obj h a) (d.H a) (data (d.row a)) := by
  have m := d.cert.step (d.valid (next h a))
    ((obj_mem h _ _).mpr (next_gt h _)) (d.entry a)
  rw [d.prefix_eq ((next_gt h a).le)] at m
  rw [record]
  exact m

noncomputable def D (a : StrictCofinalityIndex β) := fst (data (d.row a))
noncomputable def T (a : StrictCofinalityIndex β) := fst (snd (data (d.row a)))
def Loss (i : Bool) (a : StrictCofinalityIndex β) (r : Obj β) :=
  Mem r (result i (data (d.row a)))

structure Tables (a : StrictCofinalityIndex β) (A B : Obj β) (Q : Bool → Obj β) : Prop where
  stage : d.J.stages (obj h a) A
  display : d.D a = HighDisplay.ran h A
  bits : Answers (Bits h) (d.H a) (d.D a) B
  blocks : ∀ i, Answers (Blocked h W d.ℓ i) (d.H a) (d.D a) (Q i)
  votes_eq : d.T a = votes d.L W (obj h a) (d.H a) A (d.D a) (Q false) (Q true)
  losses_eq : ∀ i r, d.Loss i a r ↔
    Lose d.L i (obj h a) (d.H a) A (d.D a) B (d.T a) r

theorem tables (a : StrictCofinalityIndex β) : ∃ A B Q, d.Tables a A B Q := by
  obtain ⟨A, B, P, Q, g, t, p, q, e⟩ := d.step a
  have y : d.D a = HighDisplay.ran h A := by rw [D, e, output, quadruple, fst_pair]
  refine ⟨A, B, fun i => if i then Q else P, g, y, y.symm ▸ t, ?_, ?_, ?_⟩
  · intro i
    rw [y]
    cases i
    · exact p
    · exact q
  · rw [T, e, y, output, quadruple, snd_pair, fst_pair]
    rfl
  · intro i r
    cases i <;> simp only [Loss, result, T, e, y, output, quadruple, snd_pair, fst_pair,
      Bool.false_eq_true, ↓reduceIte, mem_losses]

theorem small (a : StrictCofinalityIndex β) : Small (d.D a) := by
  obtain ⟨A, _, _, z⟩ := d.tables a
  rw [z.display]
  exact d.J.small_ran _ _ z.stage

theorem sub {F : Obj β} (p : d.J.stages (obj h a) A) (q : d.J.stages (obj h b) F)
    (l : a ≤ b) : Included A F := by
  rcases l.eq_or_lt with rfl | e
  · obtain rfl := (d.J.total _ (obj_cut h a)).unique p q
    exact fun _ => id
  exact d.J.increasing _ _ _ _ p q ((obj_mem h _ _).mpr e)

theorem mono (l : a ≤ b) : Included (d.D a) (d.D b) := by
  obtain ⟨A, _, _, p⟩ := d.tables a
  obtain ⟨F, _, _, q⟩ := d.tables b
  rw [p.display, q.display]
  intro x m
  obtain ⟨i, y⟩ := (HighDisplay.mem_ran h).mp m
  exact (HighDisplay.mem_ran h).mpr ⟨i, d.sub p.stage q.stage l _ y⟩

theorem listed (g : d.J.J j P) :
    ∃ a, ∀ b ≥ a, ∀ A, d.J.stages (obj h b) A → RowAt A j P := by
  obtain ⟨n, D, q, y⟩ := d.J.cover _ _ g
  obtain ⟨a, rfl⟩ := of_cut h (d.J.index _ _ q)
  exact ⟨a, fun _ l _ r => d.sub q r l _ y⟩

theorem seen (x : Obj β) : ∃ a, ∀ b ≥ a, Mem x (d.D b) := by
  obtain ⟨j, g⟩ := d.J.list.onto x
  obtain ⟨a, y⟩ := d.listed g
  refine ⟨a, fun b u => ?_⟩
  obtain ⟨A, _, _, p⟩ := d.tables b
  rw [p.display]
  exact (HighDisplay.mem_ran h).mpr ⟨j, y b u A p.stage⟩

end Run
end Report
end OrdinalRecursion.Splitting
