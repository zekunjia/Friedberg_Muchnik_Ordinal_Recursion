module

public import Friedberg_Muchnik_Ordinal_Recursion.Definability.Strict
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.Minima

@[expose] public section

namespace OrdinalRecursion

open Ordinal Order

universe u

variable {β ν δ : Ordinal.{u}}

structure ListsLevel (ν : Ordinal.{u}) (E : Obj β → Obj β → Prop) : Prop where
  domain : ∀ x y, E x y → Cut ν x
  single : ∀ x y z, E x y → E x z → y = z
  onto : ∀ y, ∃ x, E x y

def StrictList (β ν : Ordinal.{u}) : Prop :=
  ν ≤ β ∧ ∃ E : Obj β → Obj β → Prop, StrictGraph Mem E ∧ ListsLevel ν E

def StrictCofinal (β ν : Ordinal.{u}) : Prop :=
  ν ≤ projectum β ∧ ∃ f : Ordinal.{u} → Ordinal.{u},
    (∀ i < ν, f i < projectum β) ∧ (∀ j < projectum β, ∃ i < ν, j ≤ f i) ∧
    StrictGraph (@Mem β) (Graph ν f)

/-- Least domain of a cofinal map into the projectum with a strict graph. -/
noncomputable def kappa (β : Ordinal.{u}) : Ordinal.{u} :=
  sInf {ν | StrictCofinal β ν}

/-- Least domain of a listing of the level with a strict graph. -/
noncomputable def theta (β : Ordinal.{u}) : Ordinal.{u} :=
  sInf {ν | StrictList β ν}

def HasNames (β : Ordinal.{u}) : Prop :=
  ∃ E : Obj β → Obj β → Prop, Native2 Mem E ∧ ListsLevel (projectum β) E

theorem HasNames.list (h : IsSuccLimit β) (e : HasNames β) :
    StrictList β (projectum β) := by
  obtain ⟨E, n, s⟩ := e
  exact ⟨projectum_le h, E, SigmaOne.strict n, s⟩

theorem theta_spec (h : IsSuccLimit β) (e : HasNames β) : StrictList β (theta β) :=
  csInf_mem (s := {ν | StrictList β ν}) ⟨_, e.list h⟩

theorem theta_min (a : StrictList β ν) : theta β ≤ ν :=
  csInf_le (s := {ν | StrictList β ν}) ⟨0, fun _ _ => zero_le⟩ a

theorem theta_le (h : IsSuccLimit β) (e : HasNames β) : theta β ≤ projectum β :=
  theta_min (e.list h)

theorem projectumCof_strict (h : IsSuccLimit β) : StrictCofinal β (projectumCof β) := by
  obtain ⟨le, f, hf, cof⟩ := recCof_spec h (projectum_le h)
  exact ⟨le, f, hf.maps, cof, SigmaOne.strict hf.native⟩

theorem kappa_spec (h : IsSuccLimit β) : StrictCofinal β (kappa β) :=
  csInf_mem (s := {ν | StrictCofinal β ν}) ⟨_, projectumCof_strict h⟩

theorem kappa_min (a : StrictCofinal β ν) : kappa β ≤ ν :=
  csInf_le (s := {ν | StrictCofinal β ν}) ⟨0, fun _ _ => zero_le⟩ a

theorem kappa_le (h : IsSuccLimit β) : kappa β ≤ projectumCof β :=
  kappa_min (projectumCof_strict h)

theorem kappa_limit (h : IsSuccLimit β) : IsSuccLimit (kappa β) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨le, f, hf, cof, g⟩ := kappa_spec h
  have l := projectum_limit h
  obtain ⟨i, hi, _⟩ := cof 0 l.pos
  refine Ordinal.isSuccLimit_iff.2 ⟨ne_of_gt (lt_of_le_of_lt zero_le hi),
    isSuccPrelimit_iff_succ_lt.2 ?_⟩
  intro a ha
  refine (succ_le_iff.2 ha).lt_of_ne ?_
  intro last
  have smaller : StrictCofinal β a := by
    refine ⟨ha.le.trans le, f, fun i e => hf i (e.trans ha), ?_, ?_⟩
    · intro j hj
      obtain ⟨k, hk, ge⟩ := cof (max j (succ (f a))) (max_lt hj (l.succ_lt (hf a ha)))
      have ne : k ≠ a := by
        rintro rfl
        exact (not_le_of_gt (lt_succ (f k))) ((le_max_right _ _).trans ge)
      have ka : k ≤ a := lt_succ_iff.1 (last.symm ▸ hk)
      exact ⟨k, ka.lt_of_ne ne, (le_max_left _ _).trans ge⟩
    · have cut := Bounded.cut h (ha.le.trans (le.trans (projectum_le h)))
        (@Term.coord (Obj β) 2 0)
      refine (SigmaTwo.conj g (SigmaOne.strict (.matrix cut))).congr ?_
      intro w
      constructor
      · rintro ⟨⟨j, _, e, b⟩, q⟩
        exact ⟨j, toZFSet_mem_toZFSet_iff.1 (e.symm ▸ q : j.toZFSet ∈ a.toZFSet), e, b⟩
      · rintro ⟨j, hj, e, b⟩
        exact ⟨⟨j, hj.trans ha, e, b⟩, mem_toZFSet_iff.2 ⟨j, hj, e⟩⟩
  exact (not_le_of_gt ha) (kappa_min smaller)

def Internal (X : Obj β → Prop) : Prop :=
  ∃ a : Obj β, ∀ x, X x ↔ Mem x a

def Diagonal (E : Obj β → Obj β → Prop) (x : Obj β) : Prop :=
  ∃ y, E x y ∧ ¬ Mem x y

theorem ListsLevel.not_internal {E : Obj β → Obj β → Prop} (s : ListsLevel ν E) :
    ¬ Internal (Diagonal E) := by
  rintro ⟨a, ha⟩
  obtain ⟨x, e⟩ := s.onto a
  have ne : ¬ Mem x a := by
    intro hx
    obtain ⟨y, f, no⟩ := (ha x).2 hx
    exact no ((s.single x a y e f) ▸ hx)
  exact ne ((ha x).1 ⟨a, e, ne⟩)

theorem strict_diagonal (h : IsSuccLimit β) {E : Obj β → Obj β → Prop}
    (g : StrictGraph Mem E) : StrictPredicate Mem (Diagonal E) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have x := (@Term.coord (Obj β) 1 0).lift
  exact ((g.apply x .last).conj (SigmaOne.strict (.matrix (.neg (.mem x .last))))).ex

theorem threshold_forward (h : IsSuccLimit β) (names : HasNames β) (a : theta β ≤ ν) :
    ∃ X : Obj β → Prop, StrictPredicate Mem X ∧ (∀ x, X x → Cut ν x) ∧ ¬ Internal X := by
  obtain ⟨_, E, g, s⟩ := theta_spec h names
  refine ⟨Diagonal E, strict_diagonal h g, ?_, s.not_internal⟩
  rintro x ⟨y, e, _⟩
  exact (toZFSet_subset_toZFSet_iff.2 a) (s.domain _ _ e)

theorem native_diagonal (names : HasNames β) :
    ∃ X : Obj β → Prop, Native1 Mem X ∧ (∀ x, X x → Cut (projectum β) x) ∧ ¬ Internal X := by
  obtain ⟨E, g, s⟩ := names
  have x := (@Term.coord (Obj β) 1 0).lift
  refine ⟨Diagonal E, ((g.apply x .last).conj (.matrix (.neg (.mem x .last)))).ex,
    ?_, s.not_internal⟩
  rintro z ⟨y, e, _⟩
  exact s.domain _ _ e

end OrdinalRecursion
