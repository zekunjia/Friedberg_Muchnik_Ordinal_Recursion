module

public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.NativeTrace
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Diagonal
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Pullback

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Eval

universe u

variable {β : Ordinal.{u}} {j : Obj β → Obj β}

theorem projectum_embedding (h : IsSuccLimit β) :
    ∃ j : Obj β → Obj β, Native2 Mem (fun x y => j x = y) ∧
      Function.Injective j ∧ ∀ x, Cut (projectum β) (j x) := by
  obtain ⟨E, n, l⟩ := names h
  obtain ⟨F, nf, sub, tot⟩ := uniformization h (fun x i => E i x) (n.apply (.coord 1) (.coord 0))
  have e (x) := tot x (l.onto x)
  choose j tj using fun x => (e x).exists
  have m (x) := sub _ _ (tj x)
  refine ⟨j, ?_, ?_, fun x => l.domain _ _ (m x)⟩
  · exact SigmaOne.congr nf fun w => ⟨fun t => (e _).unique (tj _) t, fun t => t ▸ tj _⟩
  · intro x y eq
    exact l.single _ x y (m x) (eq.symm ▸ m y)

namespace Cover

def Hits (A : Obj β → Prop) (N : Obj β) : Prop := ∃ x, Mem x N ∧ A x

theorem hits_native {A : Obj β → Prop} (n : Native1 Mem A) : Native1 Mem (Hits A) :=
  ((SigmaOne.matrix (.mem .last (Term.coord 0).lift)).conj (n.apply .last)).ex

def RangeOn (j : Obj β → Obj β) (A : Obj β → Prop) (u : Obj β) : Prop :=
  ∃ x, A x ∧ j x = u

theorem coding (h : IsSuccLimit β) (nj : Native2 Mem (fun x y => j x = y)) :
    ∃ k, ∀ N u, diagonal h (pair k (pair N u)) ↔
      Hits (diagonal h) N ∧ RangeOn j (diagonal h) u := by
  have n := diagonal_native h
  have r : Native1 Mem (RangeOn j (diagonal h)) :=
    ((n.apply .last).conj (nj.apply .last (Term.coord 0).lift)).ex
  have m : Native2 Mem (fun N u => Hits (diagonal h) N ∧ RangeOn j (diagonal h) u) :=
    ((hits_native n).apply (.coord 0)).conj (r.apply (.coord 1))
  obtain ⟨k, e⟩ := diagonal_tag h m.pack_pairs
  refine ⟨k, fun N u => ?_⟩
  rw [← e]
  constructor
  · rintro ⟨x, y, eq, p⟩
    obtain ⟨rfl, rfl⟩ := pair_eq.1 eq
    exact p
  · exact fun p => ⟨N, u, rfl, p⟩

theorem native_pair_map (nj : Native2 Mem (fun x y => j x = y)) (k N : Obj β) :
    Native2 Mem (fun x y => pair k (pair N (j x)) = y) := by
  have x := @Term.coord (Obj β) 2 0
  have y := @Term.coord (Obj β) 2 1
  have a := Term.last (v := coords (α := Obj β) 2)
  have e := (simple_pair (Term.param k).simple
    (simple_pair (Term.param N).simple a.simple)).eq y.lift.simple
  exact ((nj.apply x.lift a).conj (.matrix e)).ex.congr (by intro w; simp)

theorem strong_of_hits (h : IsSuccLimit β) (hc : Collection β)
    (b : projectum β < β) {X : Obj β → Prop} (k : Obj β)
    (s : ∀ N, Hits (diagonal h) N ↔
      ∃ u, Cut (projectum β) u ∧ X (pair k (pair N u))) :
    Strong Mem (diagonal h) X := by
  let V := fun N => tagSupport k (tagSupport N (point h b))
  have m (N) : (∀ x, Mem x N → ¬ diagonal h x) ↔ ∀ y, Mem y (V N) → ¬ X y := by
    constructor
    · intro f y hy x
      obtain ⟨v, hv, rfl⟩ := mem_tagSupport.1 hy
      obtain ⟨u, hu, rfl⟩ := mem_tagSupport.1 hv
      obtain ⟨z, hz, e⟩ := (s N).2 ⟨u, hu, x⟩
      exact f z hz e
    · intro f z hz e
      obtain ⟨u, hu, x⟩ := (s N).1 ⟨z, hz, e⟩
      exact f _ (mem_tagSupport.2 ⟨_, mem_tagSupport.2 ⟨u, hu, rfl⟩, rfl⟩) x
  let R := fun P N U W => (∀ x, Mem x P → diagonal h x) ∧ U = (ops h).empty ∧ W = V N
  refine ⟨R, ?_, ?_⟩
  · have t := @Term.coord (Obj β) 4
    have sv := simple_tagSupport k (simple_binary tagCode (t 1).simple (Term.param (point h b)).simple)
    exact ((native_positive h hc (diagonal_native h)).apply (t 0)).conj
      (.matrix ((Bounded.eq (t 2) (.param _)).conj ((t 3).simple.eq sv)))
  · intro P N
    constructor
    · rintro ⟨p, n⟩
      exact ⟨_, _, ⟨p, rfl, rfl⟩, fun x hx => ((ops h).empty_spec x hx).elim, (m N).1 n⟩
    · rintro ⟨_, _, ⟨p, rfl, rfl⟩, _, n⟩
      exact ⟨p, (m N).2 n⟩

theorem dichotomy (h : IsSuccLimit β) (hc : Collection β) (b : projectum β < β)
    {X : Obj β → Prop} (sub : ∀ x, X x → diagonal h x) :
    Strong Mem (diagonal h) X ∨
    ∃ f : Obj β → Obj β, Native2 Mem (fun x y => f x = y) ∧
      (∀ x, diagonal h x ↔ diagonal h (f x)) ∧ ∀ x, ¬ X (f x) := by
  obtain ⟨j, nj, inj, cut⟩ := projectum_embedding h
  obtain ⟨k, e⟩ := coding h nj
  by_cases a : ∀ N, Hits (diagonal h) N → ∃ u, Cut (projectum β) u ∧ X (pair k (pair N u))
  · left
    apply strong_of_hits h hc b k
    intro N
    exact ⟨a N, fun ⟨u, _, t⟩ => ((e N u).1 (sub _ t)).1⟩
  · right
    obtain ⟨N, hit, miss⟩ := not_forall.mp a |>.imp fun N => not_imp.mp
    refine ⟨_, native_pair_map nj k N, fun x => ?_, fun x t => miss ⟨j x, cut x, t⟩⟩
    rw [e]
    constructor
    · exact fun t => ⟨hit, x, t, rfl⟩
    · rintro ⟨_, y, hy, eq⟩
      exact inj eq ▸ hy

end Cover

/-- If the projectum is proper and Σ₁ Collection holds, every finite cover of the
diagonal by subsets of it has a member strongly computing it. No definability or
disjointness assumption on the covering sets is needed. -/
theorem diagonal_finite_cover (h : IsSuccLimit β) (hc : sigmaOneCof β = β)
    (b : projectum β < β) {n : ℕ} (X : Fin n → Obj β → Prop)
    (e : ∀ x, diagonal h x ↔ ∃ i, X i x) :
    ∃ i, Strong Mem (diagonal h) (X i) := by
  have c := (collection_iff h).2 hc
  induction n with
  | zero =>
    exfalso
    apply diagonal_nonrecursive h
    have r := @Term.coord (Obj β) 1 0
    refine (SigmaOne.matrix (Bounded.eq (R := Mem) r r)).congr ?_
    intro w
    exact ⟨fun _ t => by obtain ⟨i, _⟩ := (e _).1 t; exact Fin.elim0 i, fun _ => rfl⟩
  | succ n ih =>
    rcases Cover.dichotomy h c b (X := X 0) (fun x t => (e x).2 ⟨0, t⟩) with t | ⟨f, nf, r, m⟩
    · exact ⟨0, t⟩
    · let Y := fun i : Fin n => fun x => X i.succ (f x)
      have a (x) : diagonal h x ↔ ∃ i, Y i x := by
        rw [r, e]
        constructor
        · rintro ⟨i, t⟩
          cases i using Fin.cases with
          | zero => exact (m x t).elim
          | succ i => exact ⟨i, t⟩
        · exact fun ⟨i, t⟩ => ⟨i.succ, t⟩
      obtain ⟨i, g⟩ := ih Y a
      exact ⟨i.succ, g.trans (strong_of_preimage h c nf (fun _ => Iff.rfl))⟩

theorem preimage_finite_cover (h : IsSuccLimit β) (hc : sigmaOneCof β = β)
    (b : projectum β < β) {A : Obj β → Prop} {f : Obj β → Obj β}
    (nf : Native2 Mem (fun x y => f x = y)) (r : ∀ x, diagonal h x ↔ A (f x))
    {n : ℕ} (X : Fin n → Obj β → Prop) (e : ∀ x, A x ↔ ∃ i, X i x) :
    ∃ i, Strong Mem (diagonal h) (X i) := by
  obtain ⟨i, g⟩ := diagonal_finite_cover h hc b (fun i x => X i (f x))
    (fun x => (r x).trans (e (f x)))
  exact ⟨i, g.trans (strong_of_preimage h ((collection_iff h).2 hc) nf (fun _ => Iff.rfl))⟩

theorem diagonal_binary_cover (h : IsSuccLimit β) (hc : sigmaOneCof β = β)
    (b : projectum β < β) {A B : Obj β → Prop} (e : ∀ x, diagonal h x ↔ A x ∨ B x) :
    Strong Mem (diagonal h) A ∨ Strong Mem (diagonal h) B := by
  rcases Cover.dichotomy h ((collection_iff h).2 hc) b (X := A)
    (fun x t => (e x).2 (.inl t)) with t | ⟨f, nf, r, m⟩
  · exact .inl t
  · right
    apply strong_of_preimage h ((collection_iff h).2 hc) nf
    intro x
    rw [r, e]
    exact or_iff_right (m x)

/-- Let β be admissible with β* < β and let A be β-r.e. Suppose that for each β-r.e.
B ⊆ β* some total Σ₁ map g on Sβ satisfies x ∈ B ↔ g(x) ∈ A for all x < β*.
If A is a finite union of sets Xᵢ, then A is strongly reducible to some Xᵢ. -/
theorem finite_cover_of_many_one_complete (h : IsSuccLimit β) (hc : sigmaOneCof β = β)
    (b : projectum β < β) {A : Obj β → Prop} (na : Native1 Mem A)
    (m : ∀ B : Obj β → Prop, Native1 Mem B → (∀ x, B x → Cut (projectum β) x) →
      ∃ g : Obj β → Obj β, Native2 Mem (fun x y => g x = y) ∧
        ∀ x, Cut (projectum β) x → (B x ↔ A (g x)))
    {n : ℕ} (X : Fin n → Obj β → Prop) (e : ∀ x, A x ↔ ∃ i, X i x) :
    ∃ i, Strong Mem A (X i) := by
  obtain ⟨j, nj, inj, cut⟩ := projectum_embedding h
  have nB : Native1 Mem (Cover.RangeOn j (diagonal h)) :=
    (((diagonal_native h).apply .last).conj (nj.apply .last (Term.coord 0).lift)).ex
  obtain ⟨g, ng, r⟩ := m _ nB (by rintro _ ⟨x, _, rfl⟩; exact cut x)
  have nf : Native2 Mem (fun x y => g (j x) = y) :=
    ((nj.apply (Term.coord 0).lift .last).conj
      (ng.apply .last (Term.coord 1).lift)).ex.congr (by intro w; simp)
  have k (x) : diagonal h x ↔ A (g (j x)) := by
    rw [← r _ (cut x)]
    exact ⟨fun t => ⟨x, t, rfl⟩, fun ⟨_, t, q⟩ => inj q ▸ t⟩
  obtain ⟨i, s⟩ := preimage_finite_cover h hc b nf k X e
  exact ⟨i, (diagonal_complete h na).trans s⟩

end OrdinalRecursion.Splitting
