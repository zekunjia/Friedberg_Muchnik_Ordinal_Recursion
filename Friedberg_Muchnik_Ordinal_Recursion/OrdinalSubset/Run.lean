module

public import Friedberg_Muchnik_Ordinal_Recursion.NativeRun.Recursion
public import Friedberg_Muchnik_Ordinal_Recursion.OrdinalSubset.Syntax

namespace OrdinalRecursion.OrdinalSubset

@[expose] public section

open Order Ordinal HighOrdinal
open High (field snd snd_pair fst fst_pair simple_fst simple_snd simple_field simple_matrix)
open Eval (pair)

universe u

open Balanced renaming isLimit → limit

variable {β : Ordinal.{u}} [Balanced β] {p : Predicate β} {hp : Checked p}
  {d r q H L Y k a x z : Obj β} {i : Bool} {n m t : CofinalityIndex β}

structure Construction (β : Ordinal.{u}) where
  hc : projectum β < sigmaOneCof β
  hd : OrdinalRecursion.projectumCof β = projectum β
  matrix : Predicate β
  bounded : Checked matrix
  universal : ∀ E : Obj β → Obj β → Obj β → Prop, Native3 Mem E →
    ∃ e, ∀ x U V, E x U V ↔ ∃ w, matrix ![e, x, U, V, w]

namespace Construction

variable (s : Construction β)

include s in
theorem projectum_lt : projectum β < β := s.hc.trans_le (sigmaOneCof_le limit)

def Batch (L H Y : Obj β) : Prop :=
  (∀ r, Mem r Y → Mem r L ∧ Selected s.matrix L H r) ∧
  ∀ r, Mem r L → Selected s.matrix L H r → Mem r Y

theorem Batch.exact {s : Construction β} (a : s.Batch L H Y) :
    Mem r Y ↔ Mem r L ∧ Selected s.matrix L H r :=
  ⟨a.1 _, fun g => a.2 _ g.1 g.2⟩

theorem batch_exists (L H : Obj β) : ∃ Y, s.Batch L H Y := by
  obtain ⟨Y, f⟩ := Bounded.separate (p := Selected s.matrix L H)
    (bounded_selected s.projectum_lt s.bounded (Term.param _).simple (Term.param _).simple
      (Term.coord 0).simple) L
  exact ⟨Y, fun r => (f r).mp, fun r z g => (f r).mpr ⟨z, g⟩⟩

def Rule : ObjRel4 β := fun _ i H Y => ∃ L, PoolGraph i L ∧ s.Batch L H Y

theorem rule_native : Native4 Mem s.Rule := by
  have t := @Term.coord (Obj β) 4
  have L := Term.last (v := coords (α := Obj β) 4)
  have Z := (t 3).lift.simple
  have b := bounded_selected s.projectum_lt s.bounded L.lift.simple
    (t 2).lift.lift.simple Term.last.simple
  have a := (Z.ball ((Term.last.simple.mem L.lift.simple).conj b)).conj
    (L.simple.ball (b.implies (Term.last.simple.mem Z.lift)))
  exact ((pool_spec.native.apply (t 1).lift L).conj (.matrix a)).ex

theorem single : NativeRun.Single s.Rule := by
  rintro _ _ _ _ _ _ ⟨L, a, b⟩ ⟨L', u, v⟩
  obtain rfl := (pool_spec.total _ (pool_spec.domain _ _ a)).unique a u
  exact obj_ext fun _ => b.exact.trans v.exact.symm

theorem total : NativeRun.Total s.Rule := by
  intro _ i H g
  obtain ⟨L, a, _⟩ := pool_spec.total _ g.2.1
  obtain ⟨Y, b⟩ := s.batch_exists L H
  exact ⟨Y, L, a, b⟩

def Value := NativeRun.Value s.Rule HighOrdinal.zero

def Valid := NativeRun.Valid s.Rule HighOrdinal.zero

theorem value_native : Native2 Mem s.Value :=
  (NativeRun.value_native limit s.rule_native).apply (.param _) (.coord 0) (.coord 1)

theorem valid_native : Native2 Mem s.Valid :=
  (NativeRun.valid_native limit s.rule_native).apply (.param _) (.coord 0) (.coord 1)

theorem value_total : TotalOn (sigmaOneCof β) s.Value :=
  NativeRun.values limit s.rule_native s.single s.total _

theorem valid_total : TotalOn (sigmaOneCof β) s.Valid :=
  NativeRun.histories limit s.rule_native s.single s.total _

noncomputable def action (n : CofinalityIndex β) := (s.value_total _ (number_cut n)).choose
noncomputable def history (n : CofinalityIndex β) := (s.valid_total _ (number_cut n)).choose

theorem value (n : CofinalityIndex β) : s.Value (number n) (s.action n) :=
  (s.value_total _ (number_cut n)).choose_spec.1

theorem valid (n : CofinalityIndex β) : s.Valid (number n) (s.history n) :=
  (s.valid_total _ (number_cut n)).choose_spec.1

theorem valid_iff : s.Valid k H ↔ ∃ n, k = number n ∧ H = s.history n := by
  constructor
  · intro g
    obtain ⟨n, rfl⟩ := cut_number g.2.1
    exact ⟨n, rfl, (s.valid_total _ (number_cut n)).unique g (s.valid n)⟩
  · rintro ⟨n, rfl, rfl⟩
    exact s.valid n

theorem stage (n : CofinalityIndex β) : s.Batch (level n) (s.history n) (s.action n) := by
  obtain ⟨H, v, L, f, g⟩ := s.value n
  obtain rfl := (s.valid_total _ (number_cut n)).unique v (s.valid n)
  obtain rfl := (pool_spec.total _ (number_cut n)).unique f (has_level n)
  exact g

theorem past : Mem a (s.history n) ↔ ∃ m < n, a = pair (number m) (s.action m) := by
  rw [show Mem a (s.history n) ↔ _ from NativeRun.Valid.exact s.single (s.valid n) a]
  constructor
  · rintro ⟨i, hi, Y, g, rfl⟩
    obtain ⟨m, e, rfl⟩ := mem_number hi
    obtain rfl := (s.value_total _ (number_cut m)).unique g (s.value m)
    exact ⟨m, e, rfl⟩
  · rintro ⟨m, e, rfl⟩
    exact ⟨_, number_mem.mpr e, _, s.value m, rfl⟩

def Acts (n : CofinalityIndex β) (r : Obj β) := Mem r (s.action n)

theorem acts_iff : s.Acts n r ↔ Mem r (level n) ∧ Selected s.matrix (level n) (s.history n) r :=
  (s.stage n).exact

theorem winner (v : Visible (level n) k r) (g : Admitted s.matrix (s.history n) r) :
    ∃ d, s.Acts n d ∧ ¬Higher r d := by
  obtain ⟨d, a, l⟩ := select v g
  have e := a.2.choose_spec.2.1
  exact ⟨d, s.acts_iff.mpr ⟨e.2.1, a⟩, l⟩

theorem at_iff : At (s.history n) r ↔ ∃ m < n, s.Acts m r := by
  constructor
  · rintro ⟨a, h, g⟩
    obtain ⟨m, e, rfl⟩ := s.past.mp h
    rw [snd_pair] at g
    exact ⟨m, e, g⟩
  · rintro ⟨m, e, g⟩
    exact ⟨_, s.past.mpr ⟨m, e, rfl⟩, by rw [snd_pair]; exact g⟩

theorem entered_iff : Entered (s.history n) i x ↔
    ∃ m < n, ∃ r, s.Acts m r ∧ side r = i ∧ High.field 3 r = x := by
  constructor
  · rintro ⟨a, h, r, g, w⟩
    obtain ⟨m, e, rfl⟩ := s.past.mp h
    rw [snd_pair] at g
    exact ⟨m, e, r, g, w⟩
  · rintro ⟨m, e, r, g, w⟩
    obtain ⟨a, h, f⟩ := s.at_iff.mpr ⟨m, e, g⟩
    exact ⟨a, h, r, f, w⟩

def Oracle (i : Bool) (x : Obj β) : Prop :=
  ∃ n r, s.Acts n r ∧ side r = i ∧ High.field 3 r = x

theorem earlier (w : Entered (s.history n) i x) : s.Oracle i x := by
  obtain ⟨m, _, r, a⟩ := s.entered_iff.mp w
  exact ⟨m, r, a⟩

theorem oracle_iff : s.Oracle i x ↔ ∃ n, Entered (s.history n) i x := by
  refine ⟨?_, fun ⟨_, g⟩ => s.earlier g⟩
  rintro ⟨m, r, g⟩
  exact ⟨later m, s.entered_iff.mpr ⟨m, lt_later m, r, g⟩⟩

theorem oracle_native (i : Bool) : Native1 Mem (s.Oracle i) := by
  have q := (Term.coord (α := Obj β) (n := 1) 0).lift.lift
  apply ((s.valid_native.apply Term.last.lift .last).conj
    (.matrix (bounded_entered i Term.last.simple q.simple))).ex.ex.congr
  intro w
  rw [s.oracle_iff]
  constructor
  · rintro ⟨_, _, v, m⟩
    obtain ⟨n, _, rfl⟩ := s.valid_iff.mp v
    exact ⟨n, m⟩
  · rintro ⟨n, m⟩
    exact ⟨_, _, s.valid n, m⟩

variable {s}

theorem Acts.unique (a : s.Acts n r) (b : s.Acts n d) : r = d :=
  ((s.acts_iff.mp a).2.unique (s.acts_iff.mp b).2)

theorem Acts.ok (a : s.Acts n r) : Admitted s.matrix (s.history n) r :=
  (s.acts_iff.mp a).2.1

theorem Acts.sparse (a : s.Acts n r) : Sparse (address r) (High.field 3 r) := a.ok.2.2.1.2

theorem Acts.fresh (a : s.Acts n r) : Free (s.history n) r := a.ok.2.2.2.1

theorem Acts.respects (a : s.Acts n r) (b : s.Acts m d) (lt : m < n) :
    Respects (s.history n) d r := by
  obtain ⟨v, u, g⟩ := s.at_iff.mpr ⟨m, lt, b⟩
  exact a.fresh.2.2 _ u _ g

theorem Acts.entered (a : s.Acts n r) (lt : n < m) :
    Entered (s.history m) (side r) (High.field 3 r) :=
  s.entered_iff.mpr ⟨n, lt, r, a, rfl, rfl⟩

theorem Acts.oracle (a : s.Acts n r) : s.Oracle (side r) (High.field 3 r) := ⟨n, r, a, rfl, rfl⟩

theorem oracle_cut (v : s.Oracle i x) : Cut (projectum β) x := by
  obtain ⟨_, _, g, _, rfl⟩ := v
  exact g.sparse.2.1

end Construction
end
end OrdinalRecursion.OrdinalSubset
