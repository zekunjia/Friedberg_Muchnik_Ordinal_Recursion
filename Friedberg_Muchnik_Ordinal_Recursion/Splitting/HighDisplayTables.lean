module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.HighDisplaySize
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.InitialGraph

@[expose] public section

namespace OrdinalRecursion.Splitting.HighDisplay

open Ordinal Order Eval High Tame

universe u
variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {j : Obj β → Obj β} {W P : Obj β → Obj β → Prop} {A B b G i x : Obj β}

def Entry (j : Obj β → Obj β) (P : Obj β → Obj β → Prop) (k z : Obj β) :=
  ∃ i w, j (pair i w) = k ∧ z = pair i (fst w) ∧ P i w

theorem code_native (e : Native2 Mem (fun z k => j z = k))
    {i w k : Γ → Obj β} (a : Term v i) (t : Term v w) (r : Term v k) :
    SigmaOne Mem v (fun z => j (pair (i z) (w z)) = k z) := by
  have b := Term.last.simple.eq (simple_pair a.lift.simple t.lift.simple)
  exact ((SigmaOne.matrix b).conj (e.apply .last r.lift)).ex.congr
    fun _ => ⟨fun ⟨_, eq, m⟩ => eq ▸ m, fun m => ⟨_, rfl, m⟩⟩

theorem entry_native (e : Native2 Mem (fun z k => j z = k))
    (n : Native2 Mem P) : Native2 Mem (Entry j P) := by
  have t := @Term.coord (Obj β) 2
  have i := (Term.last (v := coords (α := Obj β) 2)).lift
  have a := (t 1).lift.lift.simple.eq (simple_pair i.simple (simple_fst Term.last.simple))
  exact ((code_native e i .last (t 0).lift.lift).conj
    ((SigmaOne.matrix a).conj (n.apply i .last))).ex.ex

theorem entry_single (j₁ : Function.Injective j) :
    ∀ k x y, Entry j P k x → Entry j P k y → x = y := by
  rintro k _ _ ⟨i, w, a, rfl, _⟩ ⟨u, v, t, rfl, _⟩
  obtain ⟨rfl, rfl⟩ := pair_eq.mp (j₁ (a.trans t.symm))
  rfl

def Displayed (j : Obj β → Obj β) (W : Obj β → Obj β → Prop) (b G : Obj β) :=
  Cut (projectum β) b ∧ ∀ z, Mem z G ↔
    ∃ i w, Mem i b ∧ Mem (j (pair i w)) b ∧ W i w ∧ z = pair i (fst w)

theorem Displayed.row (d : Displayed j W b G) :
    RowAt G i x ↔ Mem i b ∧ ∃ w, Mem (j (pair i w)) b ∧ W i w ∧ x = fst w := by
  rw [RowAt, d.2]
  constructor
  · rintro ⟨l, w, m, n, t, a⟩
    obtain ⟨rfl, rfl⟩ := pair_eq.mp a
    exact ⟨m, w, n, t, rfl⟩
  · exact fun ⟨m, w, n, t, a⟩ => ⟨_, w, m, n, t, pair_eq.mpr ⟨rfl, a⟩⟩

def Keep (b A B z : Obj β) :=
  Mem (fst z) b ∧ ∃ k, Mem k b ∧ RowAt A k z ∧ ¬ RowAt B k z

theorem keep_bounded {a t d z : Γ → Obj β} (i : Simple v a)
    (r : Simple v t) (s : Simple v d) (k : Simple v z) :
    Bounded Mem v (fun w => Keep (a w) (t w) (d w) (z w)) := by
  have q := simple_pair Term.last.simple k.lift
  exact ((simple_fst k).mem i).conj (i.bex ((q.mem r.lift).conj (q.mem s.lift).neg))

noncomputable def values (h : IsSuccLimit β) (b A B : Obj β) :=
  Long.select h (parts A) (Keep b A B)

theorem simple_values (h : IsSuccLimit β) {a t d : Γ → Obj β}
    (i : Simple v a) (r : Simple v t) (s : Simple v d) :
    Simple v (fun w => values h (a w) (t w) (d w)) :=
  Long.simple_select h (P := fun w => Keep (a w) (t w) (d w)) (simple_parts r)
    (keep_bounded i.lift r.lift s.lift Term.last.simple)

theorem displayed_values (h : IsSuccLimit β) (j₁ : Function.Injective j)
    (g : InitialGraph (Entry j (fun _ _ => True)) b A)
    (r : InitialGraph (Entry j (fun i w => ¬ W i w)) b B) : Displayed j W b (values h b A B) := by
  refine ⟨g.1, fun z => ?_⟩
  rw [values, Long.mem_select h _ (keep_bounded (Term.param b).simple (Term.param A).simple
    (Term.param B).simple (Term.coord 0).simple)]
  constructor
  · rintro ⟨_, m, k, d, a, nb⟩
    obtain ⟨_, i, w, rfl, rfl, _⟩ := g.row.mp a
    rw [fst_pair] at m
    exact ⟨i, w, m, d, Classical.byContradiction fun no =>
      nb (r.row.mpr ⟨d, i, w, rfl, rfl, no⟩), rfl⟩
  · rintro ⟨i, w, m, d, t, rfl⟩
    have p := g.row.mpr ⟨d, i, w, rfl, rfl, trivial⟩
    refine ⟨(components p).2, by rw [fst_pair]; exact m, _, d, p, fun a => ?_⟩
    obtain ⟨_, l, u, e, _, n⟩ := r.row.mp a
    obtain ⟨rfl, rfl⟩ := pair_eq.mp (j₁ e)
    exact n t

theorem displayed (h : IsSuccLimit β) (pc : projectum β ≤ sigmaOneCof β)
    (e : Native2 Mem (fun z k => j z = k)) (j₁ : Function.Injective j)
    (n : Native2 Mem (fun i w => ¬ W i w)) :
    StrictGraph Mem (Displayed j W) ∧ TotalOn (projectum β) (Displayed j W) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have t := @Term.coord (Obj β) 2
  have v : Native2 Mem (fun _ _ : Obj β => True) :=
    .matrix ((Bounded.eq (R := Mem) (t 0) (t 0)).congr (fun _ => iff_true_intro rfl))
  obtain ⟨a, u⟩ := initial_graph h pc (entry_native e v) (entry_single j₁)
  obtain ⟨r, s⟩ := initial_graph h pc (entry_native e n) (entry_single j₁)
  have unique (b G H : Obj β) (p : Displayed j W b G) (q : Displayed j W b H) : G = H :=
    obj_ext fun z => (p.2 z).trans (q.2 z).symm
  constructor
  · have b := (t 0).lift.lift
    have g := (Term.last (v := coords (α := Obj β) 2)).lift
    have d := (t 1).lift.lift.simple.eq (simple_values h b.simple g.simple Term.last.simple)
    refine ((a.apply b g).conj ((r.apply b .last).conj (SigmaOne.matrix d).strict)).ex.ex.congr ?_
    intro w
    constructor
    · rintro ⟨A, B, g, f, y⟩
      exact (show w 1 = values h (w 0) A B from y).symm ▸ displayed_values h j₁ g f
    · intro y
      obtain ⟨A, g, _⟩ := u _ y.1
      obtain ⟨B, f, _⟩ := s _ y.1
      exact ⟨A, B, g, f, unique _ _ _ y (displayed_values h j₁ g f)⟩
  · intro b c
    obtain ⟨A, g, _⟩ := u _ c
    obtain ⟨B, f, _⟩ := s _ c
    have q := displayed_values h j₁ g f
    exact ⟨_, q, fun _ e => unique _ _ _ e q⟩

end OrdinalRecursion.Splitting.HighDisplay
