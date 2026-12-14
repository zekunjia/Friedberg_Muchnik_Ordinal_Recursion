module

public import Friedberg_Muchnik_Ordinal_Recursion.Names.StageListing

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order ZFSet StageListing

universe u
variable {β η μ : Ordinal.{u}} {n : ℕ}
  {P : Obj β → Obj β → Prop} {f : Ordinal.{u} → Ordinal.{u}}

namespace GeneratedHull

def Extra (P : Obj β → Obj β → Prop) (a : Fin n → Obj β) :
    Fin (8 + n) → Obj β → Obj β → Obj β → Prop :=
  Fin.append (Call P) (fun i _ _ z => a i = z)

theorem extra_left (a : Fin n → Obj β) (i : Fin 8) :
    Extra P a (Fin.castAdd n i) = Call P i := by simp [Extra]

theorem extra_right (a : Fin n → Obj β) (i : Fin n) :
    Extra P a (Fin.natAdd 8 i) = fun _ _ z => a i = z := by simp [Extra]

def instructions (h : IsSuccLimit β) (nf : NativeMap β η μ f)
    (inj : Set.InjOn f (Set.Iio η)) (p : Unary P) (a : Fin n → Obj β) :
    Language β (8 + n) where
  load := Load η f
  call := Extra P a
  native_load := native_load nf
  load_unique := (language h nf inj p).load_unique
  native_call := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [extra_left]
      exact native_call p j
    · rw [extra_right]
      exact .matrix (.eq (.param (a j)) (.coord 2))
  call_unique := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [extra_left]
      exact call_single p j
    · rw [extra_right]
      exact fun _ _ _ _ s t => s.symm.trans t

structure Generated (η : Ordinal.{u}) (P : Obj β → Obj β → Prop)
    (a : Fin n → Obj β) (H : Set (Obj β)) : Prop where
  contains : ∀ z : Obj β, z.val ∈ S η → z ∈ H
  constants : ∀ i, a i ∈ H
  basis : BasisClosed H
  select : ∀ x y, x ∈ H → P x y → y ∈ H
  least : ∀ K : Set (Obj β), (∀ z : Obj β, z.val ∈ S η → z ∈ K) →
    (∀ i, a i ∈ K) → BasisClosed K → (∀ x y, x ∈ K → P x y → y ∈ K) → H ⊆ K

theorem generate (h : IsSuccLimit β) (l : IsSuccLimit η) (codes : OrdinalCodes β μ)
    (nf : NativeMap β η μ f) (inj : Set.InjOn f (Set.Iio η))
    (p : Unary P) (a : Fin n → Obj β) :
    ∃ E, Native2 Mem E ∧ (∀ k x, E k x → Cut μ k) ∧
      (∀ k x y, E k x → E k y → x = y) ∧ Generated η P a {z | ∃ k, E k z} := by
  obtain ⟨E, e⟩ := (instructions h nf inj p a).listing h codes
  let H := {z | ∃ k, E k z}
  have closed (i : Fin (8+n)) (x y z) (hx : x ∈ H) (hy : y ∈ H)
      (t : Extra P a i x y z) : z ∈ H := e.closed i x y z hx hy t
  have basis : BasisClosed H := by
    intro i x y hx hy
    apply closed (Fin.castAdd n i.succ) x y _ hx hy
    rw [extra_left]
    rfl
  have seed : ∀ z : Obj β, z.val ∈ S η → z ∈ H := by
    apply basis.contains_level l
    intro ν hn
    let z : Obj β := ⟨C ν, (C_mem_S h).2 (hn.trans_le nf.dom)⟩
    have t := nf.maps ν hn
    have g : Load η f (point h (t.trans_le nf.cod)) z :=
      (load_iff h nf.dom _ _).2 ⟨ν, hn, rfl, rfl⟩
    exact ⟨z, e.leaf _ z ((cut_point h _).2 t) g, rfl⟩
  refine ⟨E, e.native, e.domain, e.single, seed, ?_, basis, ?_, ?_⟩
  · intro i
    have empty : (ops h).empty ∈ H := seed _ (empty_mem_S l)
    apply closed (Fin.natAdd 8 i) _ _ _ empty empty
    rw [extra_right]
  · intro x y hx t
    apply closed (Fin.castAdd n 0) _ _ _ hx hx
    rw [extra_left]
    exact t
  · rintro K b ha bc step z ⟨k, hk⟩
    refine e.least K ?_ ?_ k z hk
    · intro _ x _ g
      obtain ⟨ν, hn, _, eq⟩ := (load_iff h nf.dom _ x).1 g
      apply b
      rw [← eq]
      exact (C_mem_S l).2 hn
    · intro i
      change ∀ x y z, x ∈ K → y ∈ K → Extra P a i x y z → z ∈ K
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [extra_left]
        intro x y w hx hy rule
        cases j using Fin.cases with
        | zero => exact step x w hx rule
        | succ j =>
          change Eval.op j x y = w at rule
          exact rule ▸ bc j x y hx hy
      · rw [extra_right]
        rintro _ _ _ _ _ rfl
        exact ha j

end GeneratedHull
end OrdinalRecursion
