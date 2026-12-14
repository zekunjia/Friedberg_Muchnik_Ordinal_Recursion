module

public import Friedberg_Muchnik_Ordinal_Recursion.Issue.Result
public import Friedberg_Muchnik_Ordinal_Recursion.Issue.Survival
public import Friedberg_Muchnik_Ordinal_Recursion.Single.Short

namespace OrdinalRecursion.Issue.Engine

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses Greedy NativeRun

universe u
variable {β κ : Ordinal.{u}} {E : Obj β → Prop} {U : Obj β → Obj β → Prop}
  {h : IsSuccLimit β} {l : CofBelow β} {hk : κ ≤ projectum β}
  {z t s H V B P R M d e q r x y : Obj β}
  (D : Engine h l hk E U)

def Oracle (z y : Obj β) : Prop :=
  (Cut (projectum β) y ∧ ¬Domain h κ y ∧ y ≠ oneObj h) ∨
  (Domain h κ y ∧ ∃ t V, Value D.Next z t V ∧ ¬Mem y (High.field 1 V))

theorem oracle_native : Native2 Mem D.Oracle := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have c := @Term.coord (Obj β) 2
  have d := bounded_domain h l hk (c 1)
  have off := (Bounded.cut h (projectum_le h) (c 1)).conj
    (d.neg.conj (Bounded.eq (c 1) (.param (oneObj h))).neg)
  have s := Term.last (v := coords (α := Obj β) 2)
  have v := Term.last (v := Bind (coords (α := Obj β) 2))
  have m := (simple_fst (simple_snd v.simple)).mem_term (c 1).lift.lift
  have drop := (D.value_native.apply (c 0).lift.lift s.lift v).conj (SigmaOne.matrix m.neg)
  exact (SigmaOne.matrix off).disj ((SigmaOne.matrix d).conj drop.ex.ex)

theorem oracle_below (m : D.Oracle z y) : Cut (projectum β) y :=
  m.elim And.left (fun a => within h l hk a.1)

def Never (z d y : Obj β) : Prop :=
  ∀ b, Cut (sigmaOneCof β) b → ¬U (snd z) (Eval.triple (token d) y b)

theorem account (z : Obj β) (cy : Cut (projectum β) y) :
    ¬D.Oracle z y ↔ y = oneObj h ∨
      ∃ t d F, D.Result z t d F ∧ Mem y (batch h l F) ∧ Never (U := U) z d y := by
  constructor
  · intro no
    by_cases eq : y = oneObj h
    · exact .inl eq
    right
    have dom : Domain h κ y := by
      by_contra nd
      exact no (.inl ⟨cy, nd, eq⟩)
    by_contra bad
    have all : D.AlwaysReleased z y := by
      intro t d u a
      obtain ⟨F, r⟩ := D.result_total a.1 a.2.1
      by_contra miss
      exact bad ⟨t, d, F, r, (D.batch_iff r).mpr ⟨u, a⟩, fun b hb m => miss ⟨b, hb, m⟩⟩
    exact no (.inr ⟨dom, D.removed all dom⟩)
  · rintro (rfl | ⟨t, d, F, r, m, none⟩)
    · exact fun a => a.elim (fun b => b.2.2 rfl) (fun b => no_one h l hk b.1)
    · obtain ⟨u, a⟩ := (D.batch_iff r).mp m
      obtain ⟨V, v, _⟩ := D.values z t (D.starts_info r.1).1
      have dom := D.domain v (mem_meet.mp (D.assigned_pool v a).2.1).2
      rintro (b | ⟨_, s, W, w, drop⟩)
      · exact b.2.1 dom
      · exact drop (D.survives a w (fun b hb =>
          none b ((isOrdinal_toZFSet _).isTransitive.mem_trans hb (D.time w))))

def A (z i : Obj β) : Obj β → Prop := D.Oracle (Eval.pair i z)

theorem A_native (z i : Obj β) : Native1 Mem (D.A z i) :=
  D.oracle_native.apply (.param (Eval.pair i z)) (.coord 0)

theorem A_account (z i : Obj β) (cy : Cut (projectum β) y) :
    ¬D.A z i y ↔ y = oneObj h ∨
      ∃ t d F, D.Result (Eval.pair i z) t d F ∧ Mem y (batch h l F) ∧
        ∀ b, Cut (sigmaOneCof β) b → ¬U z (Eval.triple (token d) y b) := by
  rw [A, D.account _ cy]
  simp only [Never, snd_pair]

theorem batch_survival {u F : Obj β} (m : D.Result z t d F) (b : Mem y (batch h l F))
    (v : Value D.Next z u V)
    (no : ∀ s, Mem s u → ¬U (snd z) (Eval.triple (token d) y s)) :
    Mem y (High.field 1 V) := by
  obtain ⟨_, p⟩ := (D.batch_iff m).mp b
  exact D.survives p v no

theorem batch_small {F : Obj β} (m : D.Result z t d F) :
    ¬FullSupport (projectum β) (batch h l F) := by
  have sub : OrderType.Below (batch h l F) :=
    fun _ t => ((mem_batch h l (y := objOfMem (y := batch h l F) t)).mp t).1
  rw [Single.not_full_iff h l sub]
  intro long
  obtain ⟨_, j⟩ := OrderType.inj_into h l _ long
  obtain ⟨G, g⟩ := j.compose (D.batch_injection m)
  obtain ⟨a, ha, eq⟩ := (cut_iff h (projectum_le h) _).mp
    (D.family.count_lt _ (D.starts_info m.1).2)
  rw [eq] at g
  exact (projectum_mCardinal h (l.proper h)).2 a ha (g.target h _ _)

theorem batch_row {F : Obj β} (lt : κ < projectum β) (m : D.Result z t d F)
    (b : Mem y (batch h l F)) : ∃ r, Cut κ r ∧ ∀ x, Mem x (batch h l F) → Row h κ x r := by
  obtain ⟨V, v, _⟩ := D.values z t (D.starts_info m.1).1
  obtain ⟨r, hr, fr, _⟩ := (D.batch_pool m v b).2.2 lt
  refine ⟨r, hr, ?_⟩
  intro x hx
  obtain ⟨s, _, fs, g⟩ := (D.batch_pool m v hx).2.2 lt
  obtain rfl := first_unique h l hk fr fs
  exact g

end

end OrdinalRecursion.Issue.Engine
