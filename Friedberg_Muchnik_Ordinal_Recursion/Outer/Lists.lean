module

public import Friedberg_Muchnik_Ordinal_Recursion.Outer.ListGraph
public import Friedberg_Muchnik_Ordinal_Recursion.Outer.Transport

namespace OrdinalRecursion.Outer

@[expose] public section

open Order Ordinal ZFSet Hull Selection

universe u

variable {β μ σ : Ordinal.{u}} {h : IsSuccLimit β} {a : SuccessorData β σ μ}
  {W : Obj β → Obj β → Obj β → Obj β → Prop} {n : ℕ}

structure Families (σ μ : Ordinal.{u}) (L I : Obj β) : Prop where
  list_shape : ∀ r, Mem r L → ∃ y k Z, r = Eval.pair (Eval.pair y k) Z
  list_domain : ∀ y k Z, Value L y k Z → Cut σ y ∧ Cut μ k ∧ Z.val ⊆ y.val
  list_total : ∀ y k, Cut σ y → Cut μ k → ∃! Z, Value L y k Z
  inj_shape : ∀ r, Mem r I → ∃ y x i, r = Eval.pair (Eval.pair y x) i
  inj_domain : ∀ y x i, Value I y x i → Cut σ y ∧ Mem x y ∧ Cut μ i
  inj_total : ∀ y x, Cut σ y → Mem x y → ∃ i, Value I y x i
  inj_iff : ∀ y x i z j, Value I y x i → Value I y z j → (x = z ↔ i = j)

namespace System

variable (s : Outer.System h a)

def Predicts (L : Obj β) (P : Obj β → Prop) : Prop :=
  ∃ i < σ, ∀ y (g : s.Good y), i < y → ∃ k Z,
    Value L (point h (g.2.1.trans a.card.1)) k Z ∧ ∀ x : Obj β, Mem x Z ↔ Cut y x ∧ P x

theorem lists (l : CofBelow β) :
    ∃ L I : Obj β, Families σ μ L I ∧ ∀ P, StrictPredicate Mem P → s.Predicts L P := by
  let t := supply h l a
  obtain ⟨W, w⟩ := selection_exists h t
  let D := point h t.card.1
  let U := point h t.previous.1
  let M := Record.carrier h t
  obtain ⟨L, list, ls⟩ := internal_table D U M (Entry t h W) w.entry_bounded
  let J := fun y x i => Mem x y ∧ Search t h W y (fun _ R _ => RowAt R x i)
  have jb : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {y x i : Γ → Obj β},
      Term v y → Term v x → Term v i → Bounded Mem v (fun u => J (y u) (x u) (i u)) := by
    intro Γ v y x i hy hx hi
    exact (Bounded.mem hx hy).conj (w.search_bounded hy
      (P := fun u _ R _ => RowAt R (x u) (i u))
      (.rowAt (Term.last (v := Bind v)).lift hx.lift.lift.lift hi.lift.lift.lift))
  obtain ⟨I, inj, ins⟩ := internal_table D D U J jb
  refine ⟨L, I, ⟨ls, ?_, ?_, ins, ?_, ?_, ?_⟩, ?_⟩
  · intro y k Z r
    obtain ⟨hy, hk, _, e⟩ := (list _ _ _).mp r
    exact ⟨hy, hk, fun _ m => ((e (objOfMem (y := Z) m)).mp m).1⟩
  · intro y k hy hk
    obtain ⟨j, hj, rfl⟩ := (cut_iff h t.card.1.le y).mp hy
    obtain ⟨Z, hz, e⟩ := w.entry_exists hj k
    refine ⟨Z, (list _ _ _).mpr ⟨hy, hk, hz, e⟩, ?_⟩
    intro Z' r
    obtain ⟨_, _, _, e'⟩ := (list _ _ _).mp r
    exact obj_ext (fun x => (e' x).trans (e x).symm)
  · intro y x i g
    obtain ⟨hy, _, hi, hx, _⟩ := (inj _ _ _).mp g
    exact ⟨hy, hx, hi⟩
  · intro y x hy hx
    have xd : Mem x D := (isOrdinal_toZFSet σ).isTransitive.mem_trans hx hy
    obtain ⟨j, hj, rfl⟩ := (cut_iff h t.card.1.le y).mp hy
    obtain ⟨T, R, B, z⟩ := w.total hj
    obtain ⟨_, _, _, _, _, _, _, p, _⟩ := w.spec hj z
    obtain ⟨i, hi, r⟩ := p.1 x hx
    exact ⟨i, (inj _ _ _).mpr ⟨hy, xd, hi, hx, (w.search_iff z _).mpr r⟩⟩
  · intro y x i u j r q
    obtain ⟨hy, _, hi, hx, g⟩ := (inj _ _ _).mp r
    obtain ⟨_, _, hj, hu, f⟩ := (inj _ _ _).mp q
    obtain ⟨k, hk, rfl⟩ := (cut_iff h t.card.1.le y).mp hy
    obtain ⟨T, R, B, z⟩ := w.total hk
    obtain ⟨_, _, _, _, _, _, _, p, _⟩ := w.spec hk z
    exact p.2 x hx u hu i hi j hj ((w.search_iff z _).mp g) ((w.search_iff z _).mp f)
  · intro P p
    obtain ⟨i, hi, tr⟩ := s.tail_prediction l p w
    refine ⟨i, hi, ?_⟩
    intro y g iy
    obtain ⟨T, R, B, z⟩ := w.total g.2.1
    obtain ⟨k, Z, hk, hz, r, e⟩ := tr y g iy T R B z
    have m : Mem Z M := (S_transitive σ).mem_trans hz (w.within z).1
    exact ⟨k, Z, (list _ _ _).mpr ⟨(cut_point h _).mpr g.2.1, hk, m,
      w.exact_entry g.2.1 z hk hz r (fun x u => ((e x).mp u).1)⟩, e⟩

theorem eventually_closed_family (l : CofBelow β) (P : Fin n → Obj β → Obj β → Prop)
    (p : ∀ i, StrictGraph Mem (P i)) (single : ∀ i x y z, P i x y → P i x z → y = z) :
    ∃ j < σ, ∀ y, s.Good y → j < y →
      ∀ i x z, x.val ∈ S y → Cut σ z → P i x z → Cut y z := by
  induction n with
  | zero => exact ⟨0, (a.limit h).pos, fun _ _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨i, hi, g⟩ := s.eventually_closed (p 0) (single 0)
    obtain ⟨j, hj, u⟩ := ih (fun k => P k.succ) (fun k => p _) (fun k => single _)
    refine ⟨_, max_lt hi hj, ?_⟩
    intro y t lt k
    refine Fin.cases ?_ (u y t ((le_max_right _ _).trans_lt lt)) k
    intro x z hx hz e
    have m := (s.hull y).contains_of_ordinals h (s.at_good l t).limit
      (t.2.1.trans a.card.1).le (s.load t.2.1.le) x hx
    exact t.2.2 z (g y t.2.1 ((le_max_left _ _).trans_lt lt) _ _ m e) hz

end System

theorem prediction_lists (h : IsSuccLimit β) (l : CofBelow β)
    (a : SuccessorData β (theta β) μ) :
    ∃ (s : Outer.System h a) (L I : Obj β), OrdinalClub (theta β) s.Good ∧
      StrictPredicate Mem s.Bad ∧ Families (theta β) μ L I ∧
      ∀ P, StrictPredicate Mem P → s.Predicts L P := by
  obtain ⟨s⟩ := system_exists h l a
  obtain ⟨L, I, t, r⟩ := s.lists l
  exact ⟨s, L, I, s.club l, s.bad_strict, t, r⟩

end
end OrdinalRecursion.Outer
