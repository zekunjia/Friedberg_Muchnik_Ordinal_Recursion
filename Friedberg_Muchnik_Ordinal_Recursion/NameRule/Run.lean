module

public import Friedberg_Muchnik_Ordinal_Recursion.NameRule.History

@[expose] public section

namespace OrdinalRecursion

open Order Ordinal ZFSet Decision

universe u
variable {β : Ordinal.{u}} {A : Obj β → Obj β → Obj β → Prop}
  {E : Obj β → Obj β → Prop}

noncomputable abbrev projectumObj (h : IsSuccLimit β) (l : CofBelow β) :=
  point h (l.proper h)

namespace NameRule

variable (h : IsSuccLimit β) (l : CofBelow β)

theorem prior (a : NameRule A) {j i : Ordinal.{u}} (hj : j < kappa β)
    (hi : i < j) {k : Obj β}
    (v : At A (projectumObj h l)
      (point h (hj.trans_le ((kappa_spec h).1.trans (projectum_le h)))) k) :
    ∃ m, At A (projectumObj h l)
      (point h ((hi.trans hj).trans_le ((kappa_spec h).1.trans (projectum_le h)))) m := by
  obtain ⟨_, G, g, _⟩ := v
  have t := (a.reached h l hj).1 ⟨G, g, fun _ u => (u.solves a).unique h _ (g.solves a)⟩
  exact t _ ((cut_point h _).2 hi)

def Occurs (A : Obj β → Obj β → Obj β → Prop) (i : Ordinal.{u}) : Prop :=
  ∃ hi : i < kappa β, ∃ k, At A (projectumObj h l)
    (point h (hi.trans_le ((kappa_spec h).1.trans (projectum_le h)))) k

noncomputable def length (h : IsSuccLimit β) (l : CofBelow β)
    (A : Obj β → Obj β → Obj β → Prop) : Ordinal.{u} :=
  sInf {i | ¬ Occurs h l A i}

theorem length_le (A : Obj β → Obj β → Obj β → Prop) : length h l A ≤ kappa β :=
  csInf_le (s := {i | ¬ Occurs h l A i}) ⟨0, fun _ _ => zero_le⟩
    (fun ⟨b, _⟩ => lt_irrefl _ b)

theorem length_missing (A : Obj β → Obj β → Obj β → Prop) :
    ¬ Occurs h l A (length h l A) :=
  csInf_mem (s := {i | ¬ Occurs h l A i}) ⟨kappa β, fun ⟨b, _⟩ => lt_irrefl _ b⟩

theorem occurs_iff (a : NameRule A) {i : Ordinal.{u}} :
    Occurs h l A i ↔ i < length h l A := by
  constructor
  · rintro ⟨hi, k, m⟩
    apply lt_of_not_ge
    intro ge
    apply length_missing h l A
    rcases ge.eq_or_lt with eq | lt
    · rw [eq]
      exact ⟨hi, k, m⟩
    · exact ⟨lt.trans hi, a.prior h l hi lt m⟩
  · intro lt
    exact Classical.byContradiction fun no => lt.not_ge
      (csInf_le (s := {i | ¬ Occurs h l A i}) ⟨0, fun _ _ => zero_le⟩ no)

theorem maximal (a : NameRule A) {i : Ordinal.{u}} (hi : i < kappa β) :
    (∃! G, Pass A (projectumObj h l) (point h ((short_cut h hi).trans_le (projectum_le h))) G)
      ↔ i ≤ length h l A := by
  rw [projectumObj, a.reached h l hi]
  constructor
  · intro all
    by_contra! lt
    exact length_missing h l A ⟨lt.trans hi, all (point h ((short_cut h (lt.trans hi)).trans_le
      (projectum_le h))) ((cut_point h _).2 lt)⟩
  · intro le x hx
    obtain ⟨j, hj, rfl⟩ := (cut_iff h ((short_cut h hi).le.trans (projectum_le h)) x).1 hx
    obtain ⟨_, v⟩ := (a.occurs_iff h l).2 (hj.trans_le le)
    exact v

theorem never_stops (a : NameRule A)
    (step : ∀ i, Cut (kappa β) i → ∀ G, Pass A (projectumObj h l) i G → ∃ y, A i G y) :
    length h l A = kappa β := by
  apply (length_le h l A).eq_of_not_lt
  intro lt
  obtain ⟨G, g, _⟩ := (a.maximal h l lt).2 le_rfl
  have t := (cut_point h ((short_cut h lt).trans_le (projectum_le h))).2 lt
  obtain ⟨y, v⟩ := step _ t G g
  exact length_missing h l A ⟨lt, y, t, G, g, v⟩

end NameRule

namespace RecordRule

def ByName (E : Obj β → Obj β → Prop) (A : Obj β → Obj β → Obj β → Prop)
    (i G k : Obj β) : Prop := ∃ x, E k x ∧ A i G x

theorem rule (h : IsSuccLimit β) (e : Presentation E)
    (bad : Native3 Mem (fun i G y => ¬ A i G y))
    (single : ∀ i G x y, A i G x → A i G y → x = y) :
    NameRule (ByName E A) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  refine ⟨?_, ?_, ?_⟩
  · have t := @Term.coord (Obj β) 3
    have no := (e.native.apply (t 2).lift .last).conj
      (bad.apply (t 0).lift (t 1).lift .last)
    refine ((SigmaOne.matrix (Bounded.cut h (projectum_le h) (t 2)).neg).disj
      no.ex).congr ?_
    intro w
    constructor
    · rintro (out | ⟨x, ex, fail⟩) ⟨y, ey, yes⟩
      · exact out (e.list.domain _ _ ey)
      · exact fail (e.list.single _ _ _ ey ex ▸ yes)
    · intro none
      by_cases t : Cut (projectum β) (w 2)
      · obtain ⟨x, hx, _⟩ := e.total _ t
        exact .inr ⟨x, hx, fun s => none ⟨x, hx, s⟩⟩
      · exact .inl t
  · rintro i G k m ⟨x, hx, p⟩ ⟨y, hy, q⟩
    obtain rfl := single i G x y p q
    exact (e.inverse x).unique hx hy
  · rintro _ _ _ ⟨x, ex, _⟩
    exact e.list.domain _ _ ex

def Record (p : Obj β) (E : Obj β → Obj β → Prop) (A : Obj β → Obj β → Obj β → Prop)
    (i x : Obj β) : Prop :=
  ∃ k, NameRule.At (ByName E A) p i k ∧ E k x

theorem strict (h : IsSuccLimit β) (e : Presentation E) (p : Obj β)
    (a : NameRule (ByName E A)) : StrictGraph Mem (Record p E A) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have t := @Term.coord (Obj β) 2
  exact (((a.at_strict h p).apply (t 0).lift .last).conj
    (e.native.apply .last (t 1).lift).strict).ex

theorem unique (h : IsSuccLimit β) (e : Presentation E) (p : Obj β)
    (a : NameRule (ByName E A)) (i x y : Obj β)
    (r : Record p E A i x) (s : Record p E A i y) : x = y := by
  obtain ⟨k, hk, ek⟩ := r
  obtain ⟨m, hm, em⟩ := s
  obtain rfl := a.at_single h hk hm
  exact e.list.single _ _ _ ek em

end RecordRule
end OrdinalRecursion
