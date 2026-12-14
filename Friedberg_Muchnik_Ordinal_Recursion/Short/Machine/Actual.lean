module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Machine.Reach

@[expose] public section

namespace OrdinalRecursion.Short.Machine
open Order Ordinal Schedule Addresses Single High

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

variable {h l} {B : Base h l} (D : Machine B)

noncomputable def hist (t : StrictCofinalityIndex β) := (D.past t).choose
noncomputable def raw (t : StrictCofinalityIndex β) := (D.rec_all t).choose
noncomputable def table (t : StrictCofinalityIndex β) := (D.view (D.past t).choose_spec.1).choose
noncomputable def info (t : StrictCofinalityIndex β) := (D.stamped (D.rec_all t).choose_spec).choose
noncomputable def key (t : StrictCofinalityIndex β) := (D.present.inverse (selectThin B t)).choose
noncomputable def bound (t : StrictCofinalityIndex β) := (mark_exists h l t (D.table t)).choose
noncomputable def cmd (t : StrictCofinalityIndex β) := fst (fst (D.raw t))
noncomputable def datum (t : StrictCofinalityIndex β) := fst (D.cmd t)
noncomputable def responseAt (t : StrictCofinalityIndex β) := response (D.raw t)
noncomputable def time (t : StrictCofinalityIndex β) := exposed (D.raw t)

theorem hist_ok (t : StrictCofinalityIndex β) : D.Past (obj h t) (D.hist t) :=
  (D.past t).choose_spec.1
theorem raw_ok (t : StrictCofinalityIndex β) : D.Rec (obj h t) (D.raw t) :=
  (D.rec_all t).choose_spec
theorem table_ok (t : StrictCofinalityIndex β) :
    View h l D.E (Project h l) (obj h t) (D.hist t) (D.table t) :=
  (D.view (D.hist_ok t)).choose_spec
theorem info_ok (t : StrictCofinalityIndex β) : D.Meta (D.raw t) (D.info t) :=
  (D.stamped (D.raw_ok t)).choose_spec
theorem key_ok (t : StrictCofinalityIndex β) : D.E (D.key t) (selectThin B t) :=
  (D.present.inverse (selectThin B t)).choose_spec.1
theorem bound_ok (t : StrictCofinalityIndex β) : Mark h l (obj h t) (D.table t) (D.bound t) :=
  (mark_exists h l t (D.table t)).choose_spec

noncomputable def mark (t : StrictCofinalityIndex β) := ((in_domain h l).1 (D.bound_ok t).1).choose

theorem mark_eq (t : StrictCofinalityIndex β) : D.bound t = obj h (D.mark t) :=
  ((in_domain h l).1 (D.bound_ok t).1).choose_spec

theorem prior_eq {t n : StrictCofinalityIndex β} {X : Obj β} :
    Prior D.E (D.hist n) (obj h t) X ↔ t < n ∧ X = D.raw t := by
  rw [D.prior (D.hist_ok n), obj_mem]
  exact and_congr_right fun _ =>
    ⟨fun e => D.rec_unique e (D.raw_ok _), fun e => e.symm ▸ D.raw_ok _⟩

theorem row_at {t n : StrictCofinalityIndex β} (a : t < n) :
    RowAt (D.table n) (obj h t) (D.info t) :=
  ((D.table_ok n).row h l (projection h l) (D.prior_eq.2 ⟨a, rfl⟩) ((obj_mem h _ _).2 a)).2
    (D.info_ok t).2.1

theorem cell_eq {t n : StrictCofinalityIndex β} (a : t < n) :
    cell h l (D.table n) (obj h t) = D.info t :=
  cell_at h l (view_functional D.present (D.table_ok n)) (D.info_ok t).1 (D.row_at a)

theorem step_ok (t : StrictCofinalityIndex β) : D.M (obj h t) (D.hist t) (D.raw t) := by
  obtain ⟨_, H, v, a⟩ := D.rec_step (D.raw_ok t)
  rwa [← (D.past t).unique v (D.hist_ok t)]

theorem shape (t : StrictCofinalityIndex β) :
    D.raw t = Eval.pairTriple (D.cmd t) (D.time t) (D.responseAt t) (snd (D.raw t)) := by
  obtain ⟨_, _, _, _, e, _⟩ := D.sol.shape _ _ _ (D.step_ok t)
  simp only [cmd, responseAt, response, time, exposed, e, Eval.pairTriple,
    Eval.triple, fst_pair, snd_pair]

theorem program (t : StrictCofinalityIndex β) : Program B D.E D.z (obj h t) (D.hist t) (D.cmd t) ∧
    ∀ data, D.cmd t = blank h data → D.responseAt t = zeroObj h := by
  obtain ⟨_, _, _, _, e, p, _, b⟩ := D.sol.shape _ _ _ (D.step_ok t)
  simp only [cmd, responseAt, response, e, Eval.pairTriple, Eval.triple, fst_pair, snd_pair]
  exact ⟨p, fun _ q => (b _ q).2⟩

theorem actual (t : StrictCofinalityIndex β) :
    PrimaryAt B D.E (obj h t) (D.hist t) (D.table t) (D.key t) (D.bound t) (D.cmd t) ∨
      (¬B.Primary t ∧ Rest h l (obj h t) (D.table t) (D.key t) (D.bound t) (D.cmd t)) := by
  obtain ⟨_, G, k, r, v, y, m, a⟩ := (D.program t).1
  obtain rfl := v.unique h l D.present (projection h l) (D.table_ok t)
  obtain rfl := (D.present.inverse _).unique ((key_iff B _ _).1 y) (D.key_ok t)
  obtain rfl := Minimum.unique h l m (D.bound_ok t)
  exact a.imp_right fun g => ⟨(B.off_iff _).1 g.1, g.2⟩

theorem answer {t : StrictCofinalityIndex β} {data i W ν J : Obj β}
    (a : D.cmd t = Eval.quintuple data i W ν J) :
    Single.Answer h (kappa β) D.E D.L D.z i W ν J (D.time t) (D.responseAt t) := by
  apply D.sol.answer _ _ data _ _ _ _ _ _ (snd (D.raw t)) (obj_cut h t) (D.hist_ok t)
  rw [← a, ← D.shape]
  exact D.step_ok _

theorem info_eq (t : StrictCofinalityIndex β) :
    D.info t = Eval.triple (D.datum t) (D.time t) (High.tripleTail (D.info t)) := by
  obtain ⟨r, _, _, e⟩ := (D.info_ok t).2.1
  rw [e]
  simp only [High.tripleTail, Eval.triple, snd_pair]
  rfl

theorem row_info (t : StrictCofinalityIndex β) :
    ResponseRow h l (D.responseAt t) (High.tripleTail (D.info t)) := by
  obtain ⟨r, _, a, e⟩ := (D.info_ok t).2.1
  simp only [e, High.tripleTail, Eval.triple, snd_pair]
  exact a

theorem no_row (t : StrictCofinalityIndex β) :
    High.tripleTail (D.info t) = domain h l ↔ D.responseAt t = zeroObj h := by
  rcases D.row_info t with ⟨e, a⟩ | ⟨d, g, _⟩
  · exact iff_of_true a e
  · refine iff_of_false (fun eq => ?_) d
    rw [eq] at g
    exact ZFSet.mem_irrefl _ (show Mem (domain h l) (domain h l) from g)

end OrdinalRecursion.Short.Machine
