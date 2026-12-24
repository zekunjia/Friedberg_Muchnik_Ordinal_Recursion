module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TameStages
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Select

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Report

open High Eval

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d e f : Γ → Obj β}
  {W A U m t x y z : Obj β}

def Bds (W m U j : Obj β) :=
  ∀ t, Mem t W → RowAt U m t → Mem t j

def Light (W m U : Obj β) := ∃ j, Mem j W ∧ Bds W m U j

def Least (W m U j : Obj β) :=
  Mem j W ∧ Bds W m U j ∧ ∀ i, Mem i j → ¬ Bds W m U i

theorem bds (w : Simple v a) (n : Simple v b) (u : Simple v c) (j : Simple v d) :
    Bounded Mem v (fun g => Bds (a g) (b g) (c g) (d g)) :=
  w.ball (((simple_pair n.lift Term.last.simple).mem u.lift).implies
    (Term.last.simple.mem j.lift))

theorem light (w : Simple v a) (n : Simple v b) (u : Simple v c) :
    Bounded Mem v (fun g => Light (a g) (b g) (c g)) :=
  w.bex (bds w.lift n.lift u.lift Term.last.simple)

theorem least (w : Simple v a) (n : Simple v b) (u : Simple v c) (j : Simple v d) :
    Bounded Mem v (fun g => Least (a g) (b g) (c g) (d g)) :=
  (j.mem w).conj ((bds w n u j).conj
    (j.ball (bds w.lift n.lift u.lift Term.last.simple).neg))

noncomputable def slice (h : IsSuccLimit β) (W A m : Obj β) :=
  Long.select h W fun t => ∃ U, Mem U A ∧ Light W m U ∧ RowAt U m t

theorem simple_slice (h : IsSuccLimit β) (w : Simple v a) (s : Simple v b) (n : Simple v c) :
    Simple v (fun g => slice h (a g) (b g) (c g)) :=
  Long.simple_select h (P := fun g t =>
    ∃ U, Mem U (b g) ∧ Light (a g) (c g) U ∧ RowAt U (c g) t) w
    (s.lift.bex ((light w.lift.lift n.lift.lift Term.last.simple).conj
      ((simple_pair n.lift.lift Term.last.lift.simple).mem Term.last.simple)))

theorem mem_slice (h : IsSuccLimit β) :
    Mem t (slice h W A m) ↔ Mem t W ∧ ∃ U, Mem U A ∧ Light W m U ∧ RowAt U m t :=
  Long.mem_select h _ ((Term.param A).simple.bex
    ((light (Term.param W).simple (Term.param m).simple Term.last.simple).conj
      ((simple_pair (Term.param m).simple (Term.coord 0).lift.simple).mem Term.last.simple)))

variable {h : IsSuccLimit β} {δ : Ordinal.{u}} {G : Obj β}

theorem unique (w : ∀ x, Mem x W ↔ Cut δ x) (a : Least W m U x)
    (b : Least W m U y) : x = y := by
  rcases Tame.compare ((w _).mp a.1) ((w _).mp b.1) with l | e | g
  · exact (b.2.2 _ l a.2.1).elim
  · exact e
  · exact (a.2.2 _ g b.2.1).elim

theorem minimum (w : ∀ x, Mem x W ↔ Cut δ x) (l : Light W m U) :
    ∃ j, Least W m U j := by
  obtain ⟨i, ⟨a, y⟩, r⟩ :=
    (InvImage.wf (fun i : Obj β => i.val) ZFSet.mem_wf).has_min
      {i | Mem i W ∧ Bds W m U i} l
  exact ⟨i, a, y, fun j q b => r j ⟨(w j).mpr (Tame.earlier q ((w i).mp a)), b⟩ q⟩

def Length (W A m G i j : Obj β) :=
  ∃ U, Mem U A ∧ RowAt G U i ∧ Least W m U j

theorem lengths (W A m G : Obj β) : Native2 Mem (Length W A m G) :=
  .matrix ((Term.param A).simple.bex ((Bounded.rowAt (.param G) .last
    (Term.coord 0).lift).conj (least (Term.param W).simple (Term.param m).simple
      Term.last.simple (Term.coord 1).lift.simple)))

theorem uniform_bound (h : IsSuccLimit β) (pc : projectum β ≤ sigmaOneCof β)
    (w : ∀ x, Mem x W ↔ Cut (sigmaOneCof β) x) (s : Small A) (m : Obj β) :
    ∃ b, Mem b W ∧ ∀ t, Mem t (slice h W A m) → Mem t b := by
  obtain ⟨D, G, d, tot, inj⟩ := s
  obtain ⟨δ, l, rfl⟩ := (cut_iff h (projectum_le h) _).mp d
  let R i j := Cut δ i ∧ Length W A m G i j
  have r : Native2 Mem R :=
    (SigmaOne.matrix (Bounded.cut h (l.le.trans (projectum_le h)) (.coord 0))).conj
      (lengths W A m G)
  have one : ∀ i a b, R i a → R i b → a = b := by
    rintro i a b ⟨ci, U, u, v, p⟩ ⟨_, V, z, g, q⟩
    obtain rfl := (inj _ u _ z i ci i ci v g).mpr rfl
    exact unique w p q
  obtain ⟨b, cb, all⟩ := Tame.bound_stages h l (l.trans_le pc) r one
  refine ⟨b, (w b).mpr cb, fun t y => ?_⟩
  obtain ⟨mt, U, u, v, g⟩ := (mem_slice h).mp y
  obtain ⟨j, p⟩ := minimum w v
  obtain ⟨i, ci, f⟩ := tot U u
  have jb := all i j ci ((w j).mp p.1) ⟨ci, U, u, f, p⟩
  obtain ⟨k, _, e⟩ := mem_toZFSet_iff.mp cb
  have ord : b.val.IsOrdinal := e ▸ ZFSet.isOrdinal_toZFSet k
  exact ord.isTransitive.mem_trans (p.2.1 t mt g) jb

end Report
end OrdinalRecursion.Splitting
