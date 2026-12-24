module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Slices
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Visibility
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Positive

@[expose] public section

namespace OrdinalRecursion.Splitting.Report

open Ordinal Order High Eval

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {W m t : Obj β}
  {ℓ A : Obj β → Obj β} {C : Obj β → Obj β → Prop}

def X (h : IsSuccLimit β) (W : Obj β) (ℓ A : Obj β → Obj β)
    (C : Obj β → Obj β → Prop) (z : Obj β) :=
  ∃ m t, z = pair m t ∧ Mem t W ∧
    ∀ w, C m w → Mem t (ℓ w) ∨ Mem t (slice h W (A w) m)

theorem pair_X : X h W ℓ A C (pair m t) ↔ Mem t W ∧
    ∀ w, C m w → Mem t (ℓ w) ∨ Mem t (slice h W (A w) m) := by
  constructor
  · rintro ⟨u, s, e, a⟩
    obtain ⟨rfl, rfl⟩ := pair_eq.mp e
    exact a
  · exact fun a => ⟨m, t, rfl, a⟩

structure Delay (h : IsSuccLimit β) (W : Obj β) (ℓ : Obj β → Obj β) : Prop where
  native : Native2 Mem (fun w t => ℓ w = t)
  works : ∀ A C,
    (∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a : Γ → Obj β},
      Simple v a → Simple v (fun g => A (a g))) →
    Native2 Mem (fun m w => ¬ C m w) → Native1 Mem (X h W ℓ A C)
  bound : ∀ D m w, Small D → ∃ b, Mem b W ∧
    ∀ t, Mem t (ℓ w) ∨ Mem t (slice h W D m) → Mem t b

theorem delay (h : IsSuccLimit β) (pc : projectum β ≤ sigmaOneCof β)
    (hc : sigmaOneCof β < β) : ∃ ℓ, Delay h (point h hc) ℓ := by
  obtain ⟨ℓ, n, c, tail⟩ := omit_tail h pc
  let W := point h hc
  refine ⟨ℓ, n, ?_, ?_⟩
  · intro A C s a
    have t := @Term.coord (Obj β) 3
    have z := simple_slice h (Term.param W).simple (s (t 1).simple) (t 0).simple
    have b : Native3 Mem (fun m w u => slice h W (A w) m = u) :=
      .matrix (z.eq (t 2).simple)
    exact (tail C _ a b).pack_pairs
  · intro D m w d
    obtain ⟨b, v, g⟩ := uniform_bound h pc (W := W) (fun _ => Iff.rfl) d m
    have y : Cut (sigmaOneCof β) b := v
    have u := ZFSet.isOrdinal_toZFSet (sigmaOneCof β)
    rcases Tame.compare (c w) y with r | r | r
    · exact ⟨b, v, fun t x => x.elim (fun q => (u.mem y).isTransitive.mem_trans q r) (g t)⟩
    · exact ⟨b, v, fun t x => x.elim (fun q => r ▸ q) (g t)⟩
    · exact ⟨ℓ w, c w, fun t x => x.elim id
        (fun q => (u.mem (c w)).isTransitive.mem_trans (g t q) r)⟩

theorem full_row (d : Delay h W ℓ) (s : ∀ w, C m w → Small (A w)) :
    positive (X h W ℓ A C) (tagSupport m W) ↔ ¬ ∃ w, C m w := by
  constructor
  · rintro p ⟨w, q⟩
    obtain ⟨b, z, bound⟩ := d.bound (A w) m w (s w q)
    have v := p (pair m b) (mem_tagSupport.mpr ⟨b, z, rfl⟩)
    exact irreflexive b (bound b ((pair_X.mp v).2 w q))
  · intro no z t
    obtain ⟨a, m, rfl⟩ := mem_tagSupport.mp t
    exact pair_X.mpr ⟨m, fun w q => (no ⟨w, q⟩).elim⟩

end OrdinalRecursion.Splitting.Report
