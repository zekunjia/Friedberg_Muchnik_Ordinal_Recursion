module

public import Friedberg_Muchnik_Ordinal_Recursion.Eval.TermListing
public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Basis
public import Friedberg_Muchnik_Ordinal_Recursion.Jensen.History

@[expose] public section

namespace OrdinalRecursion
open Ordinal Order ZFSet

universe u

variable {β η μ : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}
  {P : Obj β → Obj β → Prop}

def Carried (H : Set (Obj β)) (x : ZFSet.{u}) : Prop := ∃ z ∈ H, z.val = x

theorem BasisClosed.rud {H : Set (Obj β)} (b : BasisClosed H)
    {n : ℕ} (e : RudExpr n) (a : Fin n → ZFSet.{u}) (ha : ∀ i, Carried H (a i)) :
    Carried H (e.eval a) := by
  have step : ∀ (j : Fin 7) (x y : Unit → ZFSet.{u}), Carried H (x ()) → Carried H (y ()) →
      Carried H ((FamilyBasis.basisExpr j).eval ![x (), y ()]) := by
    rintro j x y ⟨s, hs, es⟩ ⟨t, ht, et⟩
    refine ⟨Eval.op j s t, b j s t hs ht, ?_⟩
    have eq : (fun i => (![s, t] i).val) = ![x (), y ()] := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact es
      · exact Fin.cases et (fun i => Fin.elim0 i) i
    exact congrArg (FamilyBasis.basisExpr j).eval eq
  exact FamilyBasis.complete (A := fun g : Unit → ZFSet.{u} => Carried H (g ())) step e
    (a := fun _ => a) ha

theorem BasisClosed.contains_level {H : Set (Obj β)} (b : BasisClosed H)
    (h : IsSuccLimit η) (loads : ∀ ν < η, Carried H (C ν)) :
    ∀ z : Obj β, z.val ∈ S η → z ∈ H := by
  have gen : ∀ α ≤ η / ω, ∀ x ∈ J α, Carried H x := by
    intro α
    induction α using (show WellFounded ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) from
      wellFounded_lt).induction with
    | h α ih =>
      intro le x hx
      obtain ⟨i, hi, m⟩ := mem_J_iff.1 hx
      refine rudClosure_induction m ?_ (fun e a _ ha => b.rud e a ha)
      intro y hy
      rcases mem_union.1 hy with yes | yes
      · exact ih i hi (hi.le.trans le) y yes
      · have ie := (isNormal_mul_right omega0_pos).strictMono (hi.trans_le le)
        rw [omega0_mul_div_of_limit h] at ie
        rw [mem_singleton.1 yes, ← C_omega0_mul]
        exact loads _ ie
  intro z hz
  obtain ⟨y, hy, eq⟩ := gen _ le_rfl _ hz
  exact (Subtype.ext eq : y = z) ▸ hy

namespace StageListing

structure Unary (P : Obj β → Obj β → Prop) : Prop where
  native : Native2 Mem P
  single : ∀ i x y, P i x → P i y → x = y

def Load (η : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) (k z : Obj β) : Prop :=
  ∃ i, Graph η f i k ∧ Stage i z

theorem native_load (nf : NativeMap β η μ f) : Native2 (@Mem β) (Load η f) := by
  have t := @Term.coord (Obj β) 2
  exact ((nf.native.apply .last (t 0).lift).conj (SigmaOne.stage .last (t 1).lift)).ex

theorem load_iff (h : IsSuccLimit β) (b : η ≤ β) (k z : Obj β) :
    Load η f k z ↔ ∃ i < η, (f i).toZFSet = k.val ∧ C i = z.val := by
  constructor
  · rintro ⟨i, ⟨j, hj, ij, m⟩, g⟩
    obtain ⟨l, _, e, u⟩ := (stage_iff h).1 g
    have eq := toZFSet_injective (ij.trans e)
    subst l
    exact ⟨j, hj, m, u.symm⟩
  · rintro ⟨i, hi, e, u⟩
    exact ⟨point h (hi.trans_le b), ⟨i, hi, rfl, e⟩,
      (stage_iff h).2 ⟨i, hi.trans_le b, rfl, u.symm⟩⟩

def Call (P : Obj β → Obj β → Prop) : Fin 8 → Obj β → Obj β → Obj β → Prop :=
  Fin.cases (fun a _ z => P a z) (fun i a b z => Eval.op i a b = z)

theorem native_call (p : Unary P) (i : Fin 8) : Native3 Mem (Call P i) := by
  cases i using Fin.cases with
  | zero => exact p.native.apply (.coord 0) (.coord 2)
  | succ j =>
    have t := @Term.coord (Obj β) 3
    exact .matrix ((Eval.simple_binary (FamilyBasis.basisExpr j) (t 0).simple (t 1).simple).eq
      (t 2).simple)

theorem call_single (p : Unary P) (i : Fin 8) (a b z t : Obj β)
    (s : Call P i a b z) (u : Call P i a b t) : z = t := by
  cases i using Fin.cases with
  | zero => exact p.single _ _ _ s u
  | succ j =>
    change Eval.op j a b = z at s
    exact s.symm.trans u

def language (h : IsSuccLimit β) (nf : NativeMap β η μ f)
    (inj : Set.InjOn f (Set.Iio η)) (p : Unary P) : Language β 8 where
  load := Load η f
  call := Call P
  native_load := native_load nf
  native_call := native_call p
  load_unique := by
    intro k x y e g
    obtain ⟨i, hi, a, q⟩ := (load_iff h nf.dom k x).1 e
    obtain ⟨j, hj, b, r⟩ := (load_iff h nf.dom k y).1 g
    have eq := inj hi hj (toZFSet_injective (a.trans b.symm))
    subst j
    exact Subtype.ext (q.symm.trans r)
  call_unique := call_single p

structure EnumeratedHull (η μ : Ordinal.{u}) (P E : Obj β → Obj β → Prop) : Prop where
  native : Native2 Mem E
  domain : ∀ k x, E k x → Cut μ k
  single : ∀ k x y, E k x → E k y → x = y
  contains : ∀ z : Obj β, z.val ∈ S η → ∃ k, E k z
  basis : BasisClosed {z | ∃ k, E k z}
  select : ∀ x y, (∃ k, E k x) → P x y → ∃ k, E k y
  least : ∀ K : Set (Obj β), (∀ z : Obj β, z.val ∈ S η → z ∈ K) → BasisClosed K →
    (∀ x y, x ∈ K → P x y → y ∈ K) → ∀ z, (∃ k, E k z) → z ∈ K

theorem hull (h : IsSuccLimit β) (l : IsSuccLimit η) (codes : OrdinalCodes β μ)
    (nf : NativeMap β η μ f) (inj : Set.InjOn f (Set.Iio η)) (p : Unary P) :
    ∃ E, EnumeratedHull η μ P E := by
  obtain ⟨E, e⟩ := (language h nf inj p).listing h codes
  have basis : BasisClosed {z | ∃ k, E k z} := by
    intro i x y hx hy
    exact e.closed i.succ x y _ hx hy rfl
  refine ⟨E, e.native, e.domain, e.single, basis.contains_level l ?_, basis, ?_, ?_⟩
  · intro ν hn
    let z : Obj β := ⟨C ν, (C_mem_S h).2 (hn.trans_le nf.dom)⟩
    have t := nf.maps ν hn
    have g : Load η f (point h (t.trans_le nf.cod)) z :=
      (load_iff h nf.dom _ _).2 ⟨ν, hn, rfl, rfl⟩
    exact ⟨z, e.leaf _ z ((cut_point h _).2 t) g, rfl⟩
  · intro x y hx q
    exact e.closed 0 x x y hx hx q
  · intro K seed closed step z ez
    obtain ⟨k, r⟩ := ez
    refine e.least K ?_ ?_ k z r
    · intro i x _ g
      obtain ⟨ν, hn, _, eq⟩ := (load_iff h nf.dom i x).1 g
      apply seed
      rw [← eq]
      exact (C_mem_S l).2 hn
    · intro i a b y ha hb rule
      cases i using Fin.cases with
      | zero => exact step a y ha rule
      | succ j =>
        change Eval.op j a b = y at rule
        exact rule ▸ closed j a b ha hb

theorem names_of_codes (h : IsSuccLimit β) (codes : OrdinalCodes β (projectum β)) :
    HasNames β := by
  obtain ⟨f, nf, inj⟩ := projectum_spec h
  have u : Unary (fun x y : Obj β => x = y) :=
    ⟨.matrix (.eq (.coord 0) (.coord 1)), fun _ _ _ s t => s.symm.trans t⟩
  obtain ⟨E, e⟩ := hull h h codes nf inj u
  exact ⟨E, e.native, e.domain, e.single, fun z => e.contains z z.property⟩

end StageListing
end OrdinalRecursion
