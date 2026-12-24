module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RelativeTables

@[expose] public section

namespace OrdinalRecursion.Splitting.Numerical.Routing

open scoped Computability Classical
open Nat

noncomputable section

variable {R A B Q : ℕ → Prop} {f g x y z : ℕ → ℕ}

open Ordinal Order
open Eval hiding pair
open Pairing hiding unpair

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} (e : Enumeration h)

def code (F : Four β) (n U V : Obj β) :=
  ∃ i m x o, Decode n i m ∧ Decode i x o ∧ Included U m ∧ Included V m ∧ F x o U V

theorem code_native (h : IsSuccLimit β) {F : Four β} (f : Native4 Mem F) : Native3 Mem (code F) := by
  let v := coords (α := Obj β) 3
  have c (i : Fin 3) := (@Term.coord (Obj β) 3 i).lift.lift.lift.lift
  have i := (Term.last (v := v)).lift.lift.lift
  have m := (Term.last (v := Bind v)).lift.lift
  have x := (Term.last (v := Bind (Bind v))).lift
  exact (((native_decode h).apply (c 0) i m).conj (((native_decode h).apply i x .last).conj
    ((SigmaOne.matrix (bounded_included (c 1).simple m.simple)).conj
      ((SigmaOne.matrix (bounded_included (c 2).simple m.simple)).conj (f.apply x .last (c 1) (c 2)))))).ex.ex.ex.ex

def proofIndex (k x o w : ℕ) :=
  pair k (pair (pair (pair (pair x o) (unpair w).1) (unpair (unpair w).2).1)
    (unpair (unpair w).2).2)

def checked (R B : ℕ → Prop) (k x o w : ℕ) (P : ℕ → Prop) :=
  R (proofIndex k x o w) ∧ ∀ j < (unpair w).1,
    (Mem (tag h j) (e.E (unpair (unpair (unpair w).2).1).1) → merge B P j) ∧
    (Mem (tag h j) (e.E (unpair (unpair (unpair w).2).1).2) → ¬ merge B P j)

theorem universal (r : Oracle h R) (P : ℕ → Prop)
    {F : ℕ →. ℕ} (a : Nat.RecursiveIn {oracle (merge B P)} F) :
    ∃ k, ∀ x o, o ∈ F x ↔ ∃ w, checked e R B k x o w P := by
  have s := simulates_number h (A := merge B P)
  obtain ⟨F, p, sound, complete⟩ := Simulates.recursiveIn h
    (fun g (u : g ∈ ({oracle (merge B P)} : Set (ℕ →. ℕ))) =>
      (Set.mem_singleton_iff.mp u).symm ▸ s) a
  obtain ⟨k, d⟩ := r.universal _ (graph_native e (code_native h p))
  refine ⟨k, fun x o => ?_⟩
  constructor
  · intro eq
    obtain ⟨U, V, ⟨l,g⟩, ⟨l',v⟩, good,w⟩ := complete x o eq
    let m := max l l'
    have hc : code F (tag h (pair (pair x o) m)) U V :=
      ⟨_,_,_,_,(decode_pair h).mpr ⟨rfl,rfl⟩,(decode_pair h).mpr ⟨rfl,rfl⟩,
       extend_bound h g (le_max_left l l'), extend_bound h v (le_max_right l l'),
       w U V (fun _ => id) (fun _ => id)⟩
    obtain ⟨z,q⟩ := (d (pair (pair (pair x o) m) (Numerical.index e U V))).mp
      (by simpa only [Numerical.index, unpair_pair, Equiv.apply_symm_apply] using hc)
    refine ⟨pair m (pair (Numerical.index e U V) z), ?_⟩
    simp only [checked, proofIndex, unpair_pair, Numerical.index, Equiv.apply_symm_apply]
    refine ⟨q, ?_⟩
    exact fun j _ => ⟨fun y => (numbers_tag h).mp (good.1 _ y),
      fun y => mt (numbers_tag h).mpr (good.2 _ y)⟩

  · rintro ⟨w, y, t⟩
    have v := (d _).mpr ⟨_, y⟩
    simp only [unpair_pair] at v
    obtain ⟨_,_,_,_,d₁,d₂,u,z,q⟩ := v
    obtain ⟨rfl,rfl⟩ := (decode_pair h).mp d₁
    obtain ⟨rfl,rfl⟩ := (decode_pair h).mp d₂
    refine sound _ _ _ _ ⟨?_,?_⟩ q
    · intro j b
      obtain ⟨i,l,rfl⟩ := (below_tag h).mp (u j b)
      exact (numbers_tag h).mpr ((t i l).1 b)
    · intro j b
      obtain ⟨i,l,rfl⟩ := (below_tag h).mp (z j b)
      exact mt (numbers_tag h).mp ((t i l).2 b)

theorem mem_dec (r : Oracle h R) (u : oracle R ≤ᵀ oracle B) (a : Total B f) (b : Total B g) :
    Dec B (fun i => Mem (tag h (f i)) (e.E (g i))) := by
  have m : oracle (fun i => Mem (e.E (unpair i).1) (e.E (unpair i).2)) ≤ᵀ oracle B :=
    r.decide u (on_pairs e (F := Mem) (.matrix (Bounded.mem (.coord 0) (.coord 1))))
      (on_pairs e (F := fun x y => ¬ Mem x y) (.matrix (Bounded.mem (.coord 0) (.coord 1)).neg))
  exact (show Dec B _ from total_iff.mp m).comp (((r.tagIndex e u).comp a).pair b)
    |>.congr fun i => by simp

def tests (r : Oracle h R) (u : oracle R ≤ᵀ oracle B) : Tests B where
  result := checked e R B
  localize := by
    intro k x o w P Q q
    have a (j : ℕ) (m : j < (unpair w).1) : merge B P j ↔ merge B Q j := by
      unfold merge
      rw [propext (q (unpair j).2 ((unpair_right_le j).trans
        (m.le.trans (unpair_left_le w))))]
    unfold checked
    refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun l => ?_
    rw [propext (a j l)]
  universal := by
    intro A P a
    simpa only [Part.mem_some_iff] using universal e r P (total_iff.mp a)
  compute := by
    intro k x o w P d a b c m
    unfold checked
    have g := Total.left.comp c
    have y := Total.right.comp c
    have v := Total.left.comp y
    have z := Total.right.comp y
    apply Dec.conj (A := fun i => R (proofIndex (k i) (x i) (o i) (w i)))
    · exact (total_iff.mp u).comp (d.pair ((((a.pair b).pair g).pair v).pair z))

    apply allBelow g
    have l := v.comp Total.left
    have q := test (Total.left.comp (R := B) Total.right)
    have t : Dec B (fun i => merge B (P (unpair i).1) (unpair i).2) := by
      have h₁ : Dec B (fun i => B (unpair (unpair i).2).2) := Total.call (Total.right.comp Total.right)
      have h₂ := m Total.left (Total.right.comp Total.right)
      apply ((q.conj h₁).disj (q.neg.conj h₂)).congr
      intro i
      unfold merge
      split <;> simp_all only [not_true, not_false_eq_true, false_and, true_and, or_false, false_or]
    exact ((mem_dec e r u Total.right (Total.left.comp l)).implies t).conj
      ((mem_dec e r u Total.right (Total.right.comp l)).implies t.neg)

end
end OrdinalRecursion.Splitting.Numerical.Routing
