module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Programs

namespace OrdinalRecursion.Long.Run

@[expose] public section

open Order Ordinal Schedule ZFSet

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h}
  {E A : Obj β → Obj β → Prop} {T : Ordinal.{u} → Ordinal.{u}}
  {L : ObjRel4 β} {O : ObjRel4 β} {P : ObjRel4 β}
  {z : Obj β} {M : ObjRel3 β} {J : ObjRel3 β}
  {raw : StrictCofinalityIndex β → Obj β} {mat : Obj β → Obj β → Obj β → Obj β → Obj β → Prop}
  {i : Bool} {m n : StrictCofinalityIndex β} {x y W : Obj β} {e : Event β ρ}

variable {G B : Obj β}

abbrev Runs (t : Labels h l ρ) (d : Displays h) (E : Obj β → Obj β → Prop)
    (T : Ordinal.{u} → Ordinal.{u}) (L : ObjRel4 β) (O : ObjRel4 β)
    (P : ObjRel4 β) (z : Obj β) (A : Obj β → Obj β → Prop)
    (M : ObjRel3 β) (J : ObjRel3 β) : Prop :=
  Batch.Solution h l E T (t.Request d) (t.Restrain d) (d.Display l) L O P z A M J

theorem pass_names (a : NameRule (RecordRule.ByName E M)) (hx : Cut (kappa β) x)
    (g : NameRule.Pass (RecordRule.ByName E M) (projectumObj h l) x G) :
    Batch.Names h l x G :=
  ⟨hx, g.1.1, g.1.2, fun j s t u v => a.single _ _ _ _ (g.2 j s u) (g.2 j t v)⟩

theorem pass_total (names : Presentation E) (sol : Runs t d E T L O P z A M J)
    (total : ∀ z n G, Batch.Names h l n G → ∃ B, P z n G B ∧ Batch.Prepared B)
    (n : StrictCofinalityIndex β) :
    ∃ G, NameRule.Pass (RecordRule.ByName E M) (projectumObj h l) (obj h n) G := by
  have eq := sol.rule.never_stops h l (by
    intro x hx G g
    have v := pass_names sol.rule hx g
    obtain ⟨X, q⟩ := (sol.step _ _ v).mpr (total z _ _ v)
    obtain ⟨k, e, _⟩ := names.inverse X
    exact ⟨k, X, e, q⟩)
  exact ((sol.rule.maximal h l n.property).mpr (eq.symm ▸ n.property.le)).exists

structure Stage (h : IsSuccLimit β) (l : CofBelow β) (E : Obj β → Obj β → Prop)
    (P : ObjRel4 β) (z : Obj β) (M : ObjRel3 β) (n : StrictCofinalityIndex β) where
  u : Input β
  j : StrictCofinalityIndex β
  H : Obj β
  χ : Obj β
  K : Obj β
  S : Obj β
  w : Obj β
  pass : NameRule.Pass (RecordRule.ByName E M) (projectumObj h l) (obj h n) H
  instruction : P z (obj h n) H (prepare h l u)
  step : M (obj h n) H (Batch.record (prepare h l u) (obj h j) χ K S w)

theorem stage_exists (names : Presentation E) (sol : Runs t d E T L O P z A M J)
    (total : ∀ z n G, Batch.Names h l n G → ∃ B, P z n G B ∧ Batch.Prepared B)
    (pack : ∀ z n G B, P z n G B → ∃ u, B = prepare h l u) (n : StrictCofinalityIndex β) :
    Nonempty (Stage h l E P z M n) := by
  obtain ⟨G, g⟩ := pass_total names sol total n
  have v := pass_names sol.rule (obj_cut h n) g
  obtain ⟨X, q⟩ := (sol.step _ _ v).mpr (total z _ _ v)
  obtain ⟨B, r, χ, K, S, w, rfl, b, _, hr, f, _⟩ := sol.shape _ _ _ q
  obtain ⟨u, rfl⟩ := pack _ _ _ _ b
  have cr : Cut (kappa β) r := by
    rcases lt_or_ge (OrdinalRecursion.projectumCof β) (theta β) with lt | ge
    · rw [variable_height h l t.long lt]
      exact hr
    · rw [f ge]
      exact obj_cut h (start h)
  obtain ⟨j, rfl⟩ := of_cut h cr
  exact ⟨u, j, G, χ, K, S, w, g, b, q⟩

namespace Stage

noncomputable def value (s : Stage h l E P z M n) : Obj β :=
  Batch.record (prepare h l s.u) (obj h s.j) s.χ s.K s.S s.w

theorem record (names : Presentation E) (a : Stage h l E P z M n) :
    RecordRule.Record (projectumObj h l) E M (obj h n) a.value := by
  obtain ⟨k, e, _⟩ := names.inverse a.value
  exact ⟨k, ⟨obj_cut h n, _, a.pass, _, e, a.step⟩, e⟩

variable (s : ∀ n, Stage h l E P z M n)

theorem record_iff (names : Presentation E) (a : NameRule (RecordRule.ByName E M)) (x X : Obj β) :
    RecordRule.Record (projectumObj h l) E M x X ↔
      ∃ m, x = obj h m ∧ X = (s m).value := by
  constructor
  · intro v
    have hx := v.choose_spec.1.1
    obtain ⟨m, rfl⟩ := of_cut h hx
    exact ⟨m, rfl, RecordRule.unique h names _ a _ _ _ v ((s m).record names)⟩
  · rintro ⟨m, rfl, rfl⟩
    exact (s m).record names

theorem prior (names : Presentation E) (a : NameRule (RecordRule.ByName E M))
    (n : StrictCofinalityIndex β)
    (x X : Obj β) :
    Single.Prior E (s n).H x X ↔ ∃ m, m < n ∧ x = obj h m ∧ X = (s m).value := by
  rw [Single.prior_iff h l a n.property (s n).pass, record_iff s names a]
  constructor
  · rintro ⟨hx, m, rfl, rfl⟩
    exact ⟨m, (obj_mem h m n).mp hx, rfl, rfl⟩
  · rintro ⟨m, lt, rfl, rfl⟩
    exact ⟨(obj_mem h m n).mpr lt, m, rfl, rfl⟩

theorem monotone (names : Presentation E) (sol : Runs t d E T L O P z A M J) :
    Monotone (fun n => (s n).j) := by
  intro m n le
  rcases le.eq_or_lt with rfl | lt
  · exact le_rfl
  have prev := (prior s names sol.rule n _ _).mpr ⟨m, lt, rfl, rfl⟩
  obtain ⟨_, _, _, _, _, _, eq, _, _, hr, f, _⟩ := sol.shape _ _ _ (s m).step
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := Batch.record_inj.mp eq
  rcases sol.increasing _ _ _ _ _ _ _ _ (s n).step _ _ _ _ _ _ _ prev hr f with mem | eq
  · exact ((obj_mem h _ _).mp mem).le
  · exact ((obj_eq h _ _).mp eq).le

end Stage

end

end OrdinalRecursion.Long.Run
