module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Programs
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.Dynamics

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

def InEvent (t : Labels h l ρ) (d : Displays h) (J : ObjRel3 β)
    (raw : StrictCofinalityIndex β → Obj β)
    (step : StrictCofinalityIndex β → Input β)
    (index : StrictCofinalityIndex β → StrictCofinalityIndex β)
    (e : Event β ρ) (x : Obj β) : Prop :=
  ∃ s W Y, Mem s (High.fst (prepare h l (step e.time))) ∧
    t.Request d (prepare h l (step e.time)) s (obj h (index e.time)) (boolObj h e.side) W ∧
    (∀ a, Mem a W → Mem a (t.eventArea e)) ∧ J (raw e.time) s Y ∧ Mem x Y

structure Execution (R : Run t d) (E : Obj β → Obj β → Prop)
    (T : Ordinal.{u} → Ordinal.{u}) (L : ObjRel4 β) (O : ObjRel4 β)
    (P : ObjRel4 β) (z : Obj β) (A : Obj β → Obj β → Prop)
    (M : ObjRel3 β) (J : ObjRel3 β)
    (mat : Obj β → Obj β → Obj β → Obj β → Obj β → Prop)
    (raw : StrictCofinalityIndex β → Obj β) : Prop where
  solution : Batch.Solution h l E T (t.Request d) (t.Restrain d) (d.Display l) L O P z A M J
  column : ∀ n, R.column n = t.col (R.step n) (obj h n)
  matrix : R.mat = mat
  live : R.live = L
  scale : R.scale = T
  descriptor : R.z = z
  inside : ∀ x, R.ledger.inside x ↔ Cut (projectum β) x
  one : R.ledger.one = oneObj h
  response : ∀ i n x, R.ledger.response i n x ↔
    Batch.Omitted (t.Request d) J (raw n) (boolObj h i) x
  respond : ∀ e x, R.respond e x ↔ InEvent t d J raw R.step R.index e x
  accounts : R.ledger.Accounts (fun i => A (boolObj h i))
  index_mono : Monotone R.index
  record : ∀ n X, RecordRule.Record (projectumObj h l) E M n X ↔
    ∃ m, n = obj h m ∧ X = raw m
  stage : ∀ n, ∃ H χ K S w, Batch.Names h l (obj h n) H ∧
    P z (obj h n) H (prepare h l (R.step n)) ∧
    M (obj h n) H (Batch.record (prepare h l (R.step n)) (obj h (R.index n)) χ K S w) ∧
    (∀ j X, Single.Prior E H j X ↔ ∃ m, m < n ∧ j = obj h m ∧ X = raw m) ∧
    (∀ i, O z H (boolObj h i) = R.ledger.Prior i n) ∧
    raw n = Batch.record (prepare h l (R.step n)) (obj h (R.index n)) χ K S w ∧
    NameRule.Pass (RecordRule.ByName E M) (projectumObj h l) (obj h n) H

structure Connections (R : Run t d) : Prop where
  width : ∀ n, Cut (Batch.width β) (R.step n).bound
  held : ∀ c, R.Commit c → ∀ n, c.stop < n →
    (R.step n).Held (boolObj h (!t.source c.block c.label)) (blockObj h c.q)
  archived : ∀ c, R.Candidate c → ∀ n, c.start < n →
    (R.step n).Archived (boolObj h (!t.source c.block c.label)) (blockObj h c.q)
  column : ∀ c, R.Commit c → t.col (R.step c.stop) (obj h c.birth) = R.column c.birth

end

end OrdinalRecursion.Long.Run
