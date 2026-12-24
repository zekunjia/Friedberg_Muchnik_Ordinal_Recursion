module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.StrictEnumerationLength

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order Pairing

universe u
variable {β μ : Ordinal.{u}}

namespace StrictEnumeration

def Repeated (β μ : Ordinal.{u}) :=
  ∃ E : Obj β → Obj β → Prop, StrictGraph Mem E ∧ ListsLevel μ E ∧
    TotalOn μ E ∧ ∀ x b, Cut μ b → ∃ i, E i x ∧ Mem b i

theorem repeat_list (h : IsSuccLimit β) (l : IsSuccLimit μ) (cl : ClosedPairs μ)
    (t : TotalStrictList β μ) : Repeated β μ := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨b, N, n, s, t⟩ := t
  let E (k x : Obj β) := Cut μ k ∧ ∃ i j, Decode k i j ∧ N i x
  have a : StrictGraph Mem E := by
    have c := @Term.coord (Obj β) 2
    have i := (Term.last (v := coords (α := Obj β) 2)).lift
    have u := ((native_decode h).apply (c 0).lift.lift i .last).strict
    exact (SigmaOne.matrix (Bounded.cut h b (c 0))).strict.conj
      (u.conj (n.apply i (c 1).lift.lift)).ex.ex
  have one : ∀ i x y, E i x → E i y → x = y := by
    rintro k x y ⟨_, i, j, r, g⟩ ⟨_, d, e, q, u⟩
    obtain ⟨rfl, rfl⟩ := Names.split_unique r q
    exact s.single _ _ _ g u
  have late (x z) (m : Cut μ z) : ∃ i, E i x ∧ Mem z i := by
    obtain ⟨i, f⟩ := s.onto x
    obtain ⟨k, t, rfl⟩ := (cut_iff h b _).1 (s.domain _ _ f)
    obtain ⟨j, d, rfl⟩ := (cut_iff h b _).1 m
    have e := l.succ_lt d
    have q := cl _ _ t e
    exact ⟨point h (q.trans_le b), ⟨(cut_point h _).2 q,
      _, point h (e.trans_le b), (decode_point h _ _ _).2 rfl, f⟩,
      (point_mem h _ _).2 ((lt_succ j).trans_le (Pairing.right_le _ _))⟩
  refine ⟨E, a, ⟨fun _ _ e => e.1, one, fun x => ?_⟩, ?_, late⟩
  · obtain ⟨i, t, _⟩ := late x (point h h.pos) ((cut_point h _).2 l.pos)
    exact ⟨i, t⟩
  intro i ci
  obtain ⟨k, m, rfl⟩ := (cut_iff h b i).1 ci
  have q := (fst_le k).trans_lt m
  have d := (snd_le k).trans_lt m
  obtain ⟨x, v, _⟩ := t (point h (q.trans_le b)) ((cut_point h _).2 q)
  have w : E (point h (m.trans_le b)) x :=
    ⟨(cut_point h _).2 m, _, point h (d.trans_le b),
      (decode_point h _ _ _).2 (code_unpair k), v⟩
  exact ⟨x, w, fun y r => one _ _ _ r w⟩

theorem repeated_iff (h : IsSuccLimit β) (b : μ ≤ β) (l : IsSuccLimit μ)
    (cl : ClosedPairs μ) :
    Repeated β μ ↔ max (kappa β) (theta β) ≤ μ := by
  constructor
  · rintro ⟨E, n, s, t, _⟩
    exact lower h ⟨b, E, n, s, t⟩
  · exact fun u => repeat_list h l cl ((total_iff h).2 ⟨b, u⟩)

theorem repeated_minimum (h : IsSuccLimit β) :
    IsLeast {μ | μ ≤ β ∧ Repeated β μ} (max (kappa β) (theta β)) := by
  obtain ⟨l, cl⟩ := length_properties h
  refine ⟨⟨(least h).1.1, repeat_list h l cl (least h).1⟩, ?_⟩
  rintro μ ⟨b, E, n, s, t, _⟩
  exact lower h ⟨b, E, n, s, t⟩

theorem omega_iff (h : IsSuccLimit β) :
    Repeated β ω ↔ kappa β = ω ∧ theta β = ω := by
  rw [repeated_iff h (omega0_le_of_isSuccLimit h) isSuccLimit_omega0
    (fun _ _ => code_lt_omega), max_le_iff]
  exact and_congr
    ⟨fun a => le_antisymm a (omega0_le_of_isSuccLimit (kappa_limit h)), fun a => a.le⟩
    ⟨fun a => le_antisymm a (omega_le_theta h), fun a => a.le⟩

end StrictEnumeration

theorem OmegaRun.enumeration_of_thresholds (h : IsSuccLimit β) (k : kappa β = ω)
    (t : theta β = ω) :
    ∃ E : Obj β → Obj β → Prop, StrictGraph Mem E ∧ ListsLevel ω E ∧
      TotalOn ω E ∧ ∀ x b, Cut ω b → ∃ i, E i x ∧ Mem b i :=
  (StrictEnumeration.omega_iff h).2 ⟨k, t⟩

end OrdinalRecursion.Splitting
