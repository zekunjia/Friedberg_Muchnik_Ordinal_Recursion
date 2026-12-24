module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.NumericalSupports
public import Friedberg_Muchnik_Ordinal_Recursion.NativeRun.History
public import Mathlib.Computability.Partrec

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical

open Ordinal Order Eval Pairing

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) {Y : Obj β → Prop} {I : SupportFamily β}
  {f : ℕ →. ℕ} {F : Four β}

theorem finite_cut (n : ℕ) : Cut (sigmaOneCof β) (tag h n) :=
  (cut_point h _).mpr ((natCast_lt_omega0 n).trans_le
    (omega0_le_of_isSuccLimit (sigmaOneCof_limit h)))

def RunPair (F : Four β) (x i z U V : Obj β) :=
  ∃ k, Decode k x i ∧ F k z U V

include h in
theorem native_runPair (n : Native4 Mem F) : Native5 Mem (RunPair F) := by
  have c (i : Fin 5) := (@Term.coord (Obj β) 5 i).lift
  exact (((native_decode h).apply .last (c 0) (c 1)).conj
    (n.apply .last (c 2) (c 3) (c 4))).ex

theorem runPair_iff {i j : ℕ} {z U V : Obj β} :
    RunPair F (tag h i) (tag h j) z U V ↔ F (tag h (Nat.pair i j)) z U V := by
  simp only [RunPair, pair_nat, exists_eq_left]

def Search (F : Four β) (x y U V : Obj β) :=
  RunPair F x y (tag h 0) U V ∧ Cut (sigmaOneCof β) y ∧
    ∀ i, Mem i y → ∃ z, Cut ω z ∧ ¬ z = tag h 0 ∧ RunPair F x i z U V

theorem search_native (n : Native4 Mem F) : Native4 Mem (Search h F) := by
  have c := @Term.coord (Obj β) 4
  have i := (Term.last (v := coords (α := Obj β) 4)).lift
  have z := Term.last (v := Bind (coords (α := Obj β) 4))
  have b := Bounded.cut h (omega0_le_of_isSuccLimit h) z
  have e := (Bounded.eq (R := Mem) z (.param (tag h 0))).neg
  have f := native_runPair h n
  have p := (SigmaOne.matrix b).conj ((SigmaOne.matrix e).conj
    (f.apply (c 0).lift.lift i z (c 2).lift.lift (c 3).lift.lift))
  exact (f.apply (c 0) (c 1) (.param (tag h 0)) (c 2) (c 3)).conj
    (p.ex.forall_below_sigmaOneCof h (c 1))

def search (f : ℕ →. ℕ) (x : ℕ) :=
  Nat.rfind (fun i => (fun m => decide (m = 0)) <$> f (Nat.pair x i))

theorem search_iff {i o : ℕ} : o ∈ search f i ↔
    0 ∈ f (Nat.pair i o) ∧ ∀ k < o, ∃ z : ℕ, z ≠ 0 ∧ z ∈ f (Nat.pair i k) := by
  refine Nat.mem_rfind.trans ?_
  constructor
  · rintro ⟨a, b⟩
    obtain ⟨z, g, p⟩ := (Part.mem_map_iff _).mp a
    obtain rfl : z = 0 := of_decide_eq_true p
    refine ⟨g, fun k m => ?_⟩
    obtain ⟨z, g, p⟩ := (Part.mem_map_iff _).mp (b m)
    exact ⟨z, of_decide_eq_false p, g⟩
  · rintro ⟨a, b⟩
    refine ⟨(Part.mem_map_iff _).mpr ⟨_, a, by decide⟩, fun {k} m => ?_⟩
    obtain ⟨z, t, r⟩ := b k m
    exact (Part.mem_map_iff _).mpr ⟨z, r, decide_eq_false t⟩

theorem Simulates.rfind (a : Simulates h I Y f) : Simulates h I Y (search f) := by
  obtain ⟨F, n, u, v⟩ := a
  refine ⟨Search h F, search_native h n, ?_, ?_⟩
  · rintro i o U V g ⟨p, _, q⟩
    refine search_iff.mpr ⟨u _ _ U V g ((runPair_iff h).mp p), fun k m => ?_⟩
    obtain ⟨z, c, e, f⟩ := q _ ((tag_mem h k o).mpr m)
    obtain ⟨r, rfl⟩ := (number_iff h).mp c
    exact ⟨r, mt (tag_eq h).mpr e, u _ _ U V g ((runPair_iff h).mp f)⟩
  · intro i o b
    obtain ⟨p, q⟩ := search_iff.mp b
    let Q := fun k U V => ∃ z, Cut ω z ∧ ¬ z = tag h 0 ∧ RunPair F (tag h i) (tag h k) z U V
    have all (k) (m : k < o) : Eventually I Y (Q k) := by
      obtain ⟨z, e, f⟩ := q k m
      exact (v _ _ f).imp fun _ _ g =>
        ⟨tag h z, cut_tag h z, mt (tag_eq h).mp e, (runPair_iff h).mpr g⟩
    refine ((v _ _ p).conj h (Eventually.all h all)).imp fun U V r =>
      ⟨(runPair_iff h).mpr r.1, finite_cut h o, fun x b => ?_⟩
    obtain ⟨k, m, rfl⟩ := (below_tag h).mp b
    exact r.2 k m

end OrdinalRecursion.Splitting.Numerical
