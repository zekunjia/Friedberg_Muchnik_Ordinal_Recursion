module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.ReportRun

@[expose] public section

namespace OrdinalRecursion.Splitting

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

namespace Report

open High Eval

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {a b c d e f : Γ → Obj β}
  {W A U m t x y z : Obj β}

open Decision Schedule Splitting.Priority

variable {h : IsSuccLimit β} {L : Ballot h} {ℓ : Obj β → Obj β} {J : HighDisplay h}
  {H P Q R B Y r j k : Obj β}

namespace Run

variable {W : Obj β} (d : Run h W) {n m₀ u v₀ o : StrictCofinalityIndex β} {b : Obj β} {i : Bool}

def Vote (b j : Obj β) :=
  ∃ l H, d.R l H ∧ ∃ z, Mem z H ∧ fst z = j ∧ Mem b (fst (snd (data z)))

def Harm (i : Bool) (r j : Obj β) :=
  ∃ l H, d.R l H ∧ ∃ z, Mem z H ∧ ¬ Mem (fst z) j ∧ Mem r (result i (data z))

theorem strict_vote : StrictGraph Mem d.Vote := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have a := fun i => (@Term.coord (Obj β) 2 i).lift.lift.lift.simple
  have H := Term.last (v := Bind (coords (α := Obj β) 2))
  have z := (Term.last (v := Bind (Bind (coords (α := Obj β) 2)))).simple
  have q := ((simple_fst z).eq (a 1)).conj ((a 0).mem (simple_fst (simple_snd (simple_data z))))
  exact ((d.cert.strict.apply Term.last.lift .last).conj
    (SigmaOne.matrix (H.simple.bex q)).strict).ex.ex

theorem strict_harm (i : Bool) : StrictGraph Mem (d.Harm i) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have a := fun i => (@Term.coord (Obj β) 2 i).lift.lift.lift.simple
  have H := Term.last (v := Bind (coords (α := Obj β) 2))
  have z := (Term.last (v := Bind (Bind (coords (α := Obj β) 2)))).simple
  have q := ((simple_fst z).mem (a 1)).neg.conj ((a 0).mem (simple_result i (simple_data z)))
  exact ((d.cert.strict.apply Term.last.lift .last).conj
    (SigmaOne.matrix (H.simple.bex q)).strict).ex.ex

theorem read_any {l : Obj β} (p : d.R l H) (m : Mem z H) : ∃ u, z = d.row u := by
  obtain ⟨v, rfl⟩ := of_cut h (d.cert.domain _ _ p)
  obtain rfl := d.at_time v p
  obtain ⟨u, _, e⟩ := d.read m
  exact ⟨u, e⟩

theorem vote {j : Obj β} : d.Vote b j ↔ ∃ u, j = obj h u ∧ Mem b (d.T u) := by
  constructor
  · rintro ⟨_, _, p, _, m, y, q⟩
    obtain ⟨u, rfl⟩ := d.read_any p m
    exact ⟨u, y.symm.trans (d.time _), q⟩
  · rintro ⟨u, rfl, q⟩
    exact ⟨_, _, d.valid _, _, d.present (next_gt h u), d.time u, q⟩

theorem voted : d.Vote b (obj h n) ↔ Mem b (d.T n) := by
  rw [vote]
  simp only [obj_eq, exists_eq_left']

theorem harmed : d.Harm i r (obj h n) ↔ ∃ u ≥ n, d.Loss i u r := by
  constructor
  · rintro ⟨_, _, p, _, m, l, q⟩
    obtain ⟨u, rfl⟩ := d.read_any p m
    rw [time, obj_mem] at l
    exact ⟨u, le_of_not_gt l, q⟩
  · rintro ⟨u, l, q⟩
    exact ⟨_, _, d.valid _, _, d.present (next_gt h u), by rw [time, obj_mem]; exact l.not_gt, q⟩

def Yes (b : Obj β) := ∃ j, d.Vote b j

theorem yes_strict : StrictPredicate Mem d.Yes :=
  (d.strict_vote.apply (Term.coord 0).lift .last).ex

theorem yes : d.Yes b ↔ ∃ n, Mem b (d.T n) :=
  ⟨fun ⟨_, g⟩ => let ⟨n, _, p⟩ := d.vote.mp g; ⟨n, p⟩,
    fun ⟨_, g⟩ => ⟨_, d.voted.mpr g⟩⟩

def Issue (P m : Obj β) :=
  d.L.Valid (fst m) ∧ d.L.Code (fst m) ∧ d.J.J (d.L.key (fst m)) P ∧
    ∃ j A, d.J.stages j A ∧ m = pair (fst m) (HighDisplay.ran h A) ∧ Mem (fst m) (snd m)

theorem issue_strict : StrictGraph Mem d.Issue := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have m := (@Term.coord (Obj β) 2 1).simple
  have r := simple_fst m
  have a := d.L.valid_bounded r
  have b := d.L.code_bounded r
  have u := d.J.strict.on_simple (d.L.simple_key r) (Term.coord 0).simple
  have p := d.J.whole.apply (v := Bind (Bind (coords 2))) Term.last.lift .last
  have z := m.lift.lift.eq (simple_pair r.lift.lift (HighDisplay.simple_ran h Term.last.simple))
  exact (SigmaOne.matrix a).strict.conj ((SigmaOne.matrix b).strict.conj
    (u.conj (p.conj (SigmaOne.matrix (z.conj (r.lift.lift.mem (simple_snd m.lift.lift)))).strict).ex.ex))

theorem issue_iff : d.Issue P m ↔ ∃ r n, d.L.Valid r ∧ d.L.Code r ∧ d.J.J (d.L.key r) P ∧
    m = pair r (d.D n) ∧ Mem r (d.D n) := by
  constructor
  · rintro ⟨v, c, j, l, A, g, e, a⟩
    obtain ⟨u, rfl⟩ := of_cut h (d.J.index _ _ g)
    obtain ⟨F, _, _, p⟩ := d.tables u
    obtain rfl := (d.J.total _ (obj_cut h u)).unique g p.stage
    have b : snd m = d.D u := by rw [p.display]; exact (congrArg snd e).trans (snd_pair ..)
    exact ⟨_, u, v, c, j, by rw [p.display]; exact e, b ▸ a⟩
  · rintro ⟨r, u, v, c, j, rfl, a⟩
    obtain ⟨F, _, _, p⟩ := d.tables u
    simp only [Issue, fst_pair, snd_pair]
    exact ⟨v, c, j, _, _, p.stage, by rw [p.display], a⟩

end Run
end Report
end OrdinalRecursion.Splitting
