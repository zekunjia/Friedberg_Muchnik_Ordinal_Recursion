module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Run
public import Friedberg_Muchnik_Ordinal_Recursion.High.Objects
public import Friedberg_Muchnik_Ordinal_Recursion.NativeRun.History

@[expose] public section

namespace OrdinalRecursion.Splitting.Avoid

open Ordinal Order High Eval

universe u

variable {β μ : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {x y r t H : Γ → Obj β}

noncomputable def batch (i : Bool) (Y : Obj β) := if i then fst (snd Y) else fst Y

noncomputable def action (Y : Obj β) := snd (snd Y)
noncomputable def block (a : Obj β) := fst (snd a)
noncomputable def offer (a : Obj β) := snd (snd a)
noncomputable def input (T : Obj β) := fst (snd T)
noncomputable def output (T : Obj β) := snd (snd T)

noncomputable def encode (h : IsSuccLimit β) (i : Bool) (u T : Obj β) :=
  triple (boolObj h i) u T

def Side (h : IsSuccLimit β) (i : Bool) (a : Obj β) :=
  a ≠ (ops h).empty ∧ fst a = boolObj h i

def Previous (i : Bool) (H x : Obj β) :=
  ∃ r, Mem r H ∧ Mem x (batch i (snd r))

def Live (i : Bool) (H V : Obj β) :=
  ∀ x, Mem x V → ¬ Previous i H x

def Protects (h : IsSuccLimit β) (i : Bool) (H x r : Obj β) :=
  Side h i (action (snd r)) ∧ Mem x (output (offer (action (snd r)))) ∧
    Live i H (output (offer (action (snd r))))

def Right (h : IsSuccLimit β) (H x : Obj β) :=
  ∃ r, Mem r H ∧ Protects h false H x r ∧ ∀ t, Mem t H → Protects h true H x t →
    ¬ Mem (block (action (snd t))) (block (action (snd r)))

def Assigned (h : IsSuccLimit β) (i : Bool) (H x : Obj β) :=
  Previous i H x ∨ (¬ Previous (!i) H x ∧ if i then Right h H x else ¬ Right h H x)

def Batches (h : IsSuccLimit β) (H A P : Obj β) :=
  ∀ i x, Mem x (batch i P) ↔ Mem x A ∧ Assigned h i H x

def Matches (h : IsSuccLimit β) (i : Bool) (u e r : Obj β) :=
  Side h i (action (snd r)) ∧ block (action (snd r)) = u ∧ fst (offer (action (snd r))) = e

def Span (h : IsSuccLimit β) (i : Bool) (u e H l : Obj β) :=
  ∀ x, Mem x l ↔ ∃ r, Mem r H ∧ Matches h i u e r ∧ (Mem x (fst r) ∨ x = fst r)

def Pending (h : IsSuccLimit β) (i : Bool) (u e H B P : Obj β) :=
  ∃ r, Mem r H ∧ Matches h i u e r ∧
    (∃ x, Mem x (input (offer (action (snd r)))) ∧ Mem x B) ∧
    ∀ x, Mem x (output (offer (action (snd r)))) → ¬ Mem x (batch i P)

def Correct (h : IsSuccLimit β) (i : Bool) (u e H B N : Obj β) :=
  ∃ l D, Span h i u e H l ∧ Stage l D ∧ N = remove D B

def Eligible (h : IsSuccLimit β) (μ : Ordinal.{u}) (R : ObjRel3 β)
    (s H B O Y : Obj β) (i : Bool) (u T : Obj β) :=
  Mem u s ∧ Cut μ u ∧ Mem T O ∧ (∃ Q, R u s Q ∧ Mem (fst T) Q) ∧
  ¬ Pending h i u (fst T) H B Y ∧ Correct h i u (fst T) H B (input T) ∧
    ∀ x, Mem x (output T) → ¬ Mem x (batch i Y)

def Step (h : IsSuccLimit β) (μ : Ordinal.{u}) (R : ObjRel3 β)
    (a b o : Obj β → Obj β) (s H Y : Obj β) :=
  Batches h H (a s) Y ∧
  ((action Y = (ops h).empty ∧ ∀ i u T, ¬ Eligible h μ R s H (b s) (o s) Y i u T) ∨
    ∃ i u T, action Y = encode h i u T ∧ Eligible h μ R s H (b s) (o s) Y i u T ∧
      ∀ j v W, Eligible h μ R s H (b s) (o s) Y j v W → ¬ Earlier j v i u)

def AllOffers (h : IsSuccLimit β) (T : Obj β) :=
  ∃ e N V, T = Eval.triple e N V ∧ SectionOfCode h e (Eval.pair N V)

def HasSteps (h : IsSuccLimit β) (μ : Ordinal.{u}) (R : ObjRel3 β)
    (a b o : Obj β → Obj β) (F : ObjRel4 β) :=
  Native4 Mem F ∧ NativeRun.Single F ∧ NativeRun.Total F ∧
    ∀ s H Y, F (ops h).empty s H Y → Step h μ R a b o s H Y

end OrdinalRecursion.Splitting.Avoid
