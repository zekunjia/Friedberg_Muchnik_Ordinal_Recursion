module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.ExecutionSpec
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.ExecutionStage

namespace OrdinalRecursion.Long.Run

@[expose] public section

open Order Ordinal Schedule ZFSet

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d}
  {E A : Obj β → Obj β → Prop} {T : Ordinal.{u} → Ordinal.{u}}
  {L : ObjRel4 β} {O : ObjRel4 β} {P : ObjRel4 β}
  {z : Obj β} {M : ObjRel3 β} {J : ObjRel3 β}
  {raw : StrictCofinalityIndex β → Obj β} {mat : Obj β → Obj β → Obj β → Obj β → Obj β → Prop}
  {i : Bool} {m n : StrictCofinalityIndex β} {x y W : Obj β} {c : Offer β ρ} {e : Event β ρ}

namespace Stage

variable (s : ∀ n, Stage h l E P z M n)

noncomputable def ledger (t : Labels h l ρ) (d : Displays h) (J : ObjRel3 β) :
    Priority.Ledger (Obj β) (StrictCofinalityIndex β) :=
  ⟨Cut (projectum β), oneObj h, fun i n x =>
    Batch.Omitted (t.Request d) J (s n).value (boolObj h i) x⟩

theorem accounts (names : Presentation E) (sol : Runs t d E T L O P z A M J) :
    (ledger s t d J).Accounts (fun i => A (boolObj h i)) := by
  intro i x
  constructor
  · intro yes
    have hx := sol.below _ _ yes
    have no := mt (sol.account (boolObj h i) x hx).mpr (not_not.mpr yes)
    exact ⟨hx, fun eq => no (.inl eq), fun n a => no (.inr ⟨_, _, (s n).record names, a⟩)⟩
  · rintro ⟨hx, ne, no⟩
    by_contra bad
    obtain eq | ⟨n, X, recX, a⟩ := (sol.account (boolObj h i) x hx).mp bad
    · exact ne eq
    obtain ⟨m, rfl, rfl⟩ := (record_iff s names sol.rule _ _).mp recX
    exact no m a

theorem previous (names : Presentation E) (sol : Runs t d E T L O P z A M J)
    (n : StrictCofinalityIndex β)
    (i : Bool) : O z (s n).H (boolObj h i) = (ledger s t d J).Prior i n := by
  funext x
  apply propext
  rw [sol.earlier _ _ _ _ (obj_cut h n) (s n).pass, Priority.Ledger.Prior]
  apply or_congr_right
  constructor
  · rintro ⟨j, X, p, a⟩
    obtain ⟨m, lt, rfl, rfl⟩ := (prior s names sol.rule n _ _).mp p
    exact ⟨m, lt, a⟩
  · rintro ⟨m, lt, a⟩
    exact ⟨_, _, (prior s names sol.rule n _ _).mpr ⟨m, lt, rfl, rfl⟩, a⟩

end Stage

theorem execution (t : Labels h l ρ) (d : Displays h)
    (mat : Obj β → Obj β → Obj β → Obj β → Obj β → Prop) (names : Presentation E)
    (sol : Batch.Solution h l E T (t.Request d) (t.Restrain d) (d.Display l) L O P z A M J)
    (total : ∀ z n G, Batch.Names h l n G → ∃ B, P z n G B ∧ Batch.Prepared B)
    (pack : ∀ z n G B, P z n G B → ∃ u, B = prepare h l u) :
    ∃ R raw, Execution (t := t) (d := d) R E T L O P z A M J mat raw := by
  let s := fun n => Classical.choice (stage_exists names sol total pack n)
  let raw := fun n => (s n).value
  let step := fun n => (s n).u
  let j := fun n => (s n).j
  let R : Run t d := ⟨step, j, Stage.ledger s t d J, fun n => t.col (step n) (obj h n),
    InEvent t d J raw step j, mat, L, T, z⟩
  refine ⟨R, raw, sol, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ => Iff.rfl, rfl,
    fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl, Stage.accounts s names sol,
    Stage.monotone s names sol, Stage.record_iff s names sol.rule, ?_⟩
  intro n
  have v := (s n).pass
  exact ⟨_, _, _, _, _, pass_names sol.rule (obj_cut h n) v, (s n).instruction, (s n).step,
    Stage.prior s names sol.rule n, Stage.previous s names sol n, rfl, v⟩

end

end OrdinalRecursion.Long.Run
