module

public import Friedberg_Muchnik_Ordinal_Recursion.Issue.Fill

namespace OrdinalRecursion.Issue.Engine

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses Greedy NativeRun

universe u
variable {β κ : Ordinal.{u}} {E : Obj β → Prop} {U : Obj β → Obj β → Prop}
  {h : IsSuccLimit β} {l : CofBelow β} {hk : κ ≤ projectum β}
  {z t s H V B P R M d e q r x y : Obj β}
  (D : Engine h l hk E U)

open Decision
variable {F G u w : Obj β}

def ReadsPosition (d V u y : Obj β) : Prop :=
  Mem u (High.field 1 d) ∧ ∃ q, Cut (projectum β) q ∧ Reads (projectum β) q (High.field 0 d) u ∧
    RowAt (High.tripleTail V) q y

section Tests
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {j a b c : Γ → Obj β}

theorem bounded_position (h : IsSuccLimit β) (l : CofBelow β)
    (hd : Term v j) (hv : Term v a) (hu : Term v b) (hy : Term v c) :
    Bounded Mem v (fun w => ReadsPosition (j w) (a w) (b w) (c w)) := by
  have read := High.simple_matrix (p := Reads (projectum β))
    (bounded_reads h (l.proper h) (.coord 0) (.coord 1) (.coord 2))
    Term.last.simple (simple_field 0 hd.lift.simple) hu.lift.simple
  have edge := (Term.last.simple_pair hy.lift).mem (simple_snd (simple_snd hv.lift.simple))
  exact ((simple_field 1 hd.simple).mem_term hu).conj
    ((Term.param (point h (l.proper h))).simple.bex (read.conj edge))

def Check (h : IsSuccLimit β) (l : CofBelow β) (d V F : Obj β) : Prop :=
  RelationOn (point h (l.proper h)) (point h (l.proper h)) F ∧
  ∀ u, Cut (projectum β) u → ∀ y, Cut (projectum β) y → (RowAt F u y ↔ ReadsPosition d V u y)

theorem bounded_check (h : IsSuccLimit β) (l : CofBelow β) (hd : Term v j)
    (hv : Term v a) (hf : Term v b) :
    Bounded Mem v (fun w => Check h l (j w) (a w) (b w)) := by
  let p := point h (l.proper h)
  have u := Term.last (v := v)
  have eq := bounded_equiv (Bounded.rowAt hf.lift.lift u.lift .last)
    (bounded_position h l hd.lift.lift hv.lift.lift u.lift .last)
  exact (bounded_relationOn (.param p) (.param p) hf).conj (.ball (.param p) (.ball (.param p) eq))

end Tests

theorem check_exists (h : IsSuccLimit β) (l : CofBelow β) (d V : Obj β) :
    ∃ F, Check h l d V F := by
  let E := fun u y => Cut (projectum β) u ∧ Cut (projectum β) y ∧ ReadsPosition d V u y
  have b : Bounded Mem (coords 2) (fun w => E (w 0) (w 1)) :=
    (Bounded.cut h (projectum_le h) (.coord 0)).conj
      ((Bounded.cut h (projectum_le h) (.coord 1)).conj
      (bounded_position h l (.param d) (.param V) (.coord 0) (.coord 1)))
  let p := point h (l.proper h)
  obtain ⟨F, c, m⟩ := internal_relation (E := E) (X := p) (Y := p) b (fun _ _ e => ⟨e.1, e.2.1⟩)
  exact ⟨F, c, fun u hu y hy => (m _ _).trans
    ((and_iff_right hu).trans (and_iff_right hy))⟩

def Result (z t d F : Obj β) : Prop :=
  D.Starts z t d ∧ High.field 3 d = fst z ∧ ∃ V, Value D.Next z t V ∧ Check h l d V F

theorem result_native : Native4 Mem D.Result := by
  have c := @Term.coord (Obj β) 4
  have eq := (simple_field 3 (c 2).simple).eq (simple_fst (c 0).simple)
  exact (D.starts_native.apply (c 0) (c 1) (c 2)).conj ((SigmaOne.matrix eq).conj
    ((D.value_native.apply (c 0).lift (c 1).lift .last).conj
      (.matrix (bounded_check h l (c 2).lift .last (c 3).lift))).ex)

theorem result_total (a : D.Starts z t d) (i : High.field 3 d = fst z) :
    ∃ F, D.Result z t d F := by
  obtain ⟨V, v, _⟩ := D.values z t (D.starts_info a).1
  obtain ⟨F, f⟩ := check_exists h l d V
  exact ⟨F, a, i, V, v, f⟩

theorem result_clean (m : D.Result z t d F) :
    RelationOn (point h (l.proper h)) (point h (l.proper h)) F := m.2.2.choose_spec.2.1

theorem result_row (m : D.Result z t d F) : RowAt F u y ↔ D.Assigned z t d u y := by
  obtain ⟨a, i, V, v, c, e⟩ := m
  constructor
  · intro r
    obtain ⟨hu, hy⟩ := c.row r
    obtain ⟨x, q, _, b, n⟩ := (e u hu y hy).mp r
    exact ⟨a, i, x, q, b, _, v, n⟩
  · rintro ⟨_, _, x, q, b, n⟩
    have hu := (isOrdinal_toZFSet _).isTransitive.mem_trans x
      (D.family.count_lt _ (D.starts_info a).2)
    obtain ⟨_, hq, hy⟩ := D.hit_info n
    exact (e _ hu _ hy).mpr ⟨x, q, hq, b, (D.hit_iff v).mp n⟩

theorem result_unique (m : D.Result z t d F) (n : D.Result z s d G) : t = s ∧ F = G := by
  obtain rfl := D.starts_unique m.1 n.1
  refine ⟨rfl, ?_⟩
  rw [← (D.result_clean m).cut_eq, ← (D.result_clean n).cut_eq]
  exact Decision.cut_eq fun _ _ _ => (D.result_row m).trans (D.result_row n).symm

noncomputable def batch (h : IsSuccLimit β) (l : CofBelow β) (F : Obj β) : Obj β :=
  (Bounded.separate (p := fun y => ∃ u, Cut (projectum β) u ∧ RowAt F u y)
    ((Term.param (point h (l.proper h))).simple.bex
      (Bounded.rowAt (.param F) .last (Term.coord 0).lift)) (point h (l.proper h))).choose

theorem mem_batch (h : IsSuccLimit β) (l : CofBelow β) :
    Mem y (batch h l F) ↔ Cut (projectum β) y ∧ ∃ u, Cut (projectum β) u ∧ RowAt F u y :=
  (Bounded.separate (p := fun y => ∃ u, Cut (projectum β) u ∧ RowAt F u y)
    ((Term.param (point h (l.proper h))).simple.bex
      (Bounded.rowAt (.param F) .last (Term.coord 0).lift)) (point h (l.proper h))).choose_spec y

theorem simple_batch (h : IsSuccLimit β) (l : CofBelow β) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
    {f : Γ → Obj β} (hf : Term v f) :
    Simple v (fun w => batch h l (f w)) :=
  (Term.param (point h (l.proper h))).simple.of_filter
    ((Term.param (point h (l.proper h))).simple.bex
      (Bounded.rowAt hf.lift.lift .last (Term.last (v := v)).lift)) (fun _ _ => mem_batch h l)

theorem batch_iff (m : D.Result z t d F) :
    Mem y (batch h l F) ↔ ∃ u, D.Assigned z t d u y := by
  rw [mem_batch]
  constructor
  · rintro ⟨_, u, _, r⟩
    exact ⟨u, (D.result_row m).mp r⟩
  · rintro ⟨u, a⟩
    have r := (D.result_row m).mpr a
    obtain ⟨hu, hy⟩ := (D.result_clean m).row r
    exact ⟨hy, u, hu, r⟩

theorem batch_injection (m : D.Result z t d F) :
    InjectionTable (batch h l F) (High.field 1 d) (OrderType.reverse F) := by
  constructor
  · intro y hy
    obtain ⟨u, a⟩ := (D.batch_iff m).mp hy
    exact ⟨u, a.2.2.1, OrderType.reverse_row.mpr ((D.result_row m).mpr a)⟩
  · intro y _ x _ u _ w _ a b
    exact (D.assigned_inj ((D.result_row m).mp (OrderType.reverse_row.mp a))
      ((D.result_row m).mp (OrderType.reverse_row.mp b))).symm

theorem result_injection (m : D.Result z t d F) (v : Value D.Next z t V)
    (e : Eligible h l (κ := κ) (meet (High.field 4 d) (High.field 1 V)) (High.field 2 d)) :
    InjectionTable (High.field 1 d) (batch h l F) F := by
  constructor
  · intro u hu
    obtain ⟨y, p⟩ := (D.assigned_iff m.1 v m.2.1 hu).mpr e
    exact ⟨y, (D.batch_iff m).mpr ⟨u, p⟩, (D.result_row m).mpr p⟩
  · intro u _ w _ y _ x _ a b
    exact D.assigned_inj ((D.result_row m).mp a) ((D.result_row m).mp b)

theorem batch_pool (m : D.Result z t d F) (v : Value D.Next z t V)
    (e : Mem y (batch h l F)) :
    Pool h l hk (meet (High.field 4 d) (High.field 1 V)) (High.field 2 d) y := by
  obtain ⟨_, p⟩ := (D.batch_iff m).mp e
  exact D.assigned_pool v p

end

end OrdinalRecursion.Issue.Engine
