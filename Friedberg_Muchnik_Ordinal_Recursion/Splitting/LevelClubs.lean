module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelClosure
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LevelOffers

@[expose] public section

namespace OrdinalRecursion.Splitting.Friedman.Levels

open Ordinal Order High Eval

universe u
variable {Γ : Type (u+1)} {v : Scope Γ (Obj height.{u})} {x : Γ → Obj height.{u}}
  {i j b T : Obj height.{u}}

def Closed (T i : Obj height.{u}) := ∀ x, Mem x i → ∃ y, Mem y i ∧ RowAt T x y

def Cluster (T i : Obj height.{u}) := ∀ x, Mem x i → ∃ y, Mem y i ∧ Mem x y ∧ Closed T y

def Everywhere (T : Obj height.{u}) := ∀ x, Mem x time → ∃ y, Mem y time ∧ RowAt T x y

theorem bounded_closed (T : Obj height.{u}) (a : Term v x) :
    Bounded Mem v (fun w => Closed T (x w)) :=
  .ball a (a.lift.simple.bex (Bounded.rowAt (.param T) Term.last.lift .last))

theorem bounded_cluster (T : Obj height.{u}) (a : Term v x) :
    Bounded Mem v (fun w => Cluster T (x w)) :=
  .ball a (a.lift.simple.bex ((Bounded.mem Term.last.lift .last).conj (bounded_closed T .last)))

theorem common_time (a : Mem i time) (d : Mem j time) :
    ∃ y, Mem y time ∧ Mem i y ∧ Mem j y := by
  obtain ⟨k, t, rfl⟩ := (cut_iff limit (one_lt_alpha.trans proper).le _).1 a
  obtain ⟨l, u, rfl⟩ := (cut_iff limit (one_lt_alpha.trans proper).le _).1 d
  have n := omegaOne_limit.succ_lt (max_lt t u)
  exact ⟨idx n, (cut_point limit _).2 n,
    (point_mem limit _ _).2 ((le_max_left _ _).trans_lt (lt_succ _)),
    (point_mem limit _ _).2 ((le_max_right _ _).trans_lt (lt_succ _))⟩

theorem unbounded_closed (t : Everywhere T) (e : Mem b time) :
    ∃ i, Mem i time ∧ Mem b i ∧ Closed T i := by
  let R := fun x z => Mem b z ∧ ∃ y, Mem y z ∧ RowAt T x y
  have r : Expanded R := by
    intro Γ Δ φ v x z a d
    have y := Argument.last (φ := φ) (v := v)
    exact ((Argument.const b).mem d).conj ((y.mem d.lift).conj
      ((a.lift.pair y).mem (.const T))).ex
  have p : ∀ x, Mem x time → ∃ z, Mem z time ∧ R x z := by
    intro x m
    obtain ⟨y, h, u⟩ := t _ m
    obtain ⟨z, n, g, o⟩ := common_time e h
    exact ⟨z, n, g, y, o, u⟩
  obtain ⟨γ, d, u, c⟩ := Expanded.close r p
  have h := (ZFSet.isOrdinal_toZFSet γ).isTransitive
  obtain ⟨_, m, a, _⟩ := c (zeroObj limit) ((cut_point limit _).2 u.pos)
  refine ⟨idx d, (cut_point limit _).2 d, h.mem_trans a m, fun x v => ?_⟩
  obtain ⟨_, z, _, y, g, q⟩ := c x v
  exact ⟨y, h.mem_trans g z, q⟩

theorem unbounded_cluster (t : Everywhere T) (e : Mem b time) :
    ∃ i, Mem i time ∧ Mem b i ∧ Closed T i ∧ Cluster T i := by
  let R := fun x z => Mem b z ∧ (∃ y, Mem y z ∧ RowAt T x y) ∧
    ∃ y, Mem y z ∧ Mem x y ∧ Closed T y
  have h : StrictGraph (@Mem height.{u}) (fun _ j => Closed T j) :=
    (SigmaOne.matrix (bounded_closed T (.coord 1))).strict
  have r : Expanded R := by
    intro Γ Δ φ v x z a d
    have y := Argument.last (φ := φ) (v := v)
    have n := ((y.mem d.lift).conj ((a.lift.pair y).mem (.const T))).ex
    have u := ((y.mem d.lift).conj ((a.lift.mem y).conj (Argument.graph h y y))).ex
    exact ((Argument.const b).mem d).conj (n.conj u)
  have p : ∀ x, Mem x time → ∃ z, Mem z time ∧ R x z := by
    intro x m
    obtain ⟨y, g, u⟩ := t _ m
    obtain ⟨i, d, a, c⟩ := unbounded_closed t m
    obtain ⟨w, n, f, o⟩ := common_time e g
    obtain ⟨z, l, k, j⟩ := common_time n d
    have s := ((ZFSet.isOrdinal_toZFSet omegaOne).mem l).isTransitive
    exact ⟨z, l, s.mem_trans f k, ⟨y, s.mem_trans o k, u⟩, i, j, a, c⟩
  obtain ⟨γ, d, u, c⟩ := Expanded.close r p
  have a := (ZFSet.isOrdinal_toZFSet γ).isTransitive
  obtain ⟨_, m, w, _⟩ := c (zeroObj limit) ((cut_point limit _).2 u.pos)
  refine ⟨idx d, (cut_point limit _).2 d, a.mem_trans w m, fun x v => ?_, fun x v => ?_⟩
  · obtain ⟨_, z, _, ⟨y, g, q⟩, _⟩ := c x v
    exact ⟨y, a.mem_trans g z, q⟩
  · obtain ⟨_, z, _, _, y, g, q⟩ := c x v
    exact ⟨y, a.mem_trans g z, q⟩

theorem unbounded_isolated (t : Everywhere T) (e : Mem b time) :
    ∃ i, Mem i time ∧ Mem b i ∧ Closed T i ∧ ¬ Cluster T i := by
  obtain ⟨i, ⟨a, m, s⟩, u⟩ := (InvImage.wf (fun i : Obj height => i.val) ZFSet.mem_wf).has_min
    {i | Mem i time ∧ Mem b i ∧ Closed T i} (unbounded_closed t e)
  refine ⟨i, a, m, s, fun c => ?_⟩
  obtain ⟨j, h, v, p⟩ := c b m
  exact u _ ⟨time_inclusion a _ h, v, p⟩ h

end OrdinalRecursion.Splitting.Friedman.Levels
