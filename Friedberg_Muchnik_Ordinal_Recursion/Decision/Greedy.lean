module

public import Friedberg_Muchnik_Ordinal_Recursion.Decision.Binary
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Greedy

@[expose] public section

open Ordinal Order ZFSet Decision

universe u
variable {β : Ordinal.{u}} {A D R H M i j e d : Obj β}
  {conf : Obj β → Obj β → Prop}

def Enabled (h : IsSuccLimit β) (conf : Obj β → Obj β → Prop)
    (A R i F : Obj β) : Prop :=
  ∃ e, Mem e A ∧ RowAt R e i ∧
    ¬∃ d, Mem d A ∧ ∃ j, Mem j i ∧ RowAt R d j ∧ conf e d ∧ RowAt F j (oneObj h)

def IsSelected (h : IsSuccLimit β) (A D R H e : Obj β) : Prop :=
  Mem e A ∧ ∃ i, Mem i D ∧ RowAt R e i ∧ RowAt H i (oneObj h)

def Run (h : IsSuccLimit β) (conf : Obj β → Obj β → Prop) (A D R H M : Obj β) : Prop :=
  Solves (Bit h (Enabled h conf A R)) D (two h) H ∧
    (∀ e, Mem e M → IsSelected h A D R H e) ∧
    ∀ e, Mem e A → IsSelected h A D R H e → Mem e M

def LocalConflict (conf : Obj β → Obj β → Prop) : Prop :=
  Bounded Mem (coords 2) (fun w => conf (w 0) (w 1))

section Formulas

variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {a r x f y m t : Γ → Obj β}

theorem LocalConflict.apply (b : LocalConflict conf) (hx : Term v x) (hy : Term v y) :
    Bounded Mem v (fun w => conf (x w) (y w)) := by
  refine Bounded.subst b (f := fun w => ![x w, y w]) ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hx
  · exact hy

theorem LocalConflict.enabled (h : IsSuccLimit β) (b : LocalConflict conf)
    (ha : Term v a) (hr : Term v r) (hx : Term v x) (hf : Simple v f) :
    Bounded Mem v (fun w => Greedy.Enabled h conf (a w) (r w) (x w) (f w)) := by
  have e := Term.last (v := v)
  have d := Term.last (v := Bind v)
  have j := Term.last (v := Bind (Bind v))
  have y := (j.simple_pair (.param (oneObj h))).mem hf.lift.lift.lift
  have bad := ha.lift.simple.bex (hx.lift.lift.simple.bex
    ((Bounded.rowAt hr.lift.lift.lift d.lift j).conj
      ((b.apply e.lift.lift d.lift).conj y)))
  exact ha.simple.bex ((Bounded.rowAt hr.lift e hx.lift).conj bad.neg)

theorem bounded_marked (h : IsSuccLimit β) (ha : Term v a) (hd : Term v t)
    (hr : Term v r) (hf : Term v f) (hx : Term v x) :
    Bounded Mem v (fun w => IsSelected h (a w) (t w) (r w) (f w) (x w)) :=
  (Bounded.mem hx ha).conj (hd.simple.bex
    ((Bounded.rowAt hr.lift hx.lift .last).conj (.rowAt hf.lift .last (.param (oneObj h)))))

theorem LocalConflict.bounded_run (h : IsSuccLimit β) (b : LocalConflict conf)
    (ha : Term v a) (hd : Term v t) (hr : Term v r) (hf : Term v f) (hm : Term v m) :
    Bounded Mem v (fun w => Run h conf (a w) (t w) (r w) (f w) (m w)) := by
  have x := Term.last (v := v)
  have can := b.enabled h ha.lift.lift hr.lift.lift x.lift
    (simple_cut x.lift.simple hf.lift.lift.simple)
  have step := (can.conj (.eq .last (.param (oneObj h)))).disj
    (can.neg.conj (.eq .last (.param (zeroObj h))))
  have trace := bounded_solves (A := fun w => Bit h (Greedy.Enabled h conf (a w) (r w)))
    hd (.param (two h)) hf step
  have mark := bounded_marked h ha.lift hd.lift hr.lift hf.lift x
  exact trace.conj ((Bounded.ball hm mark).conj (.ball ha (mark.implies (.mem .last hm.lift))))

end Formulas

theorem Run.mem_iff (h : IsSuccLimit β) (v : Run h conf A D R H M) :
    Mem e M ↔ IsSelected h A D R H e :=
  ⟨v.2.1 e, fun t => v.2.2 e t.1 t⟩

theorem Run.unique (h : IsSuccLimit β) (l : CofBelow β)
    {H' M' : Obj β} (v : Run h conf A (point h (l.proper h)) R H M)
    (w : Run h conf A (point h (l.proper h)) R H' M') :
    H = H' ∧ M = M' := by
  have eq := v.1.unique h _ w.1
  subst H'
  exact ⟨rfl, obj_ext (fun _ => (v.mem_iff h).trans (w.mem_iff h).symm)⟩

theorem LocalConflict.run (h : IsSuccLimit β) (l : CofBelow β) (b : LocalConflict conf)
    (A R : Obj β) :
    ∃ H M : Obj β, Run h conf A (point h (l.proper h)) R H M ∧
      IsFunc (projectum β).toZFSet (two h).val H.val := by
  let D := point h (l.proper h)
  have q := @Term.coord (Obj β) 2
  have st := bit_local (P := Greedy.Enabled h conf A R) h
    (b.enabled h (.param A) (.param R) (q 0) (q 1).simple)
  obtain ⟨H, ⟨v, full⟩, _⟩ := st.binary h l (fun _ _ _ _ => bit_unique h _ _ _)
  obtain ⟨M, he⟩ := Bounded.separate (p := IsSelected h A D R H)
    (bounded_marked h (.param A) (.param D) (.param R) (.param H) (.coord 0)) A
  exact ⟨H, M, ⟨v, fun e t => ((he e).mp t).2, fun e ha hm => (he e).mpr ⟨ha, hm⟩⟩, full⟩

theorem Run.bit_iff (h : IsSuccLimit β) (v : Run h conf A D R H M)
    (inj : InjectionTable A D R) (he : Mem e A) (hi : Mem i D) (r : RowAt R e i) :
    Mem e M ↔ RowAt H i (oneObj h) := by
  rw [v.mem_iff h]
  constructor
  · rintro ⟨_, j, hj, rj, t⟩
    have eq := (inj.2 e he e he i hi j hj r rj).mp rfl
    rwa [eq]
  · exact fun t => ⟨he, i, hi, r, t⟩

theorem Run.greedy (h : IsSuccLimit β) (v : Run h conf A D R H M)
    (ord : D.val.IsOrdinal) (inj : InjectionTable A D R)
    (he : Mem e A) (hi : Mem i D) (r : RowAt R e i) :
    Mem e M ↔ ¬∃ d, Mem d M ∧ ∃ j, Mem j i ∧ RowAt R d j ∧ conf e d := by
  rw [v.bit_iff h inj he hi r, v.1.positive h hi]
  constructor
  · rintro ⟨a, ha, ra, no⟩ ⟨d, hd, j, hj, rj, c⟩
    have eq := (inj.2 e he a ha i hi i hi r ra).mpr rfl
    subst a
    have mem := ((v.mem_iff h).mp hd).1
    have hj' : Mem j D := ord.isTransitive.mem_trans hj hi
    exact no ⟨d, mem, j, hj, rj, c, cut_row.mpr ⟨hj, (v.bit_iff h inj mem hj' rj).mp hd⟩⟩
  · intro no
    refine ⟨e, he, r, ?_⟩
    rintro ⟨d, hd, j, hj, rj, c, mark⟩
    have hj' : Mem j D := ord.isTransitive.mem_trans hj hi
    exact no ⟨d, (v.bit_iff h inj hd hj' rj).mpr (cut_row.mp mark).2, j, hj, rj, c⟩

theorem Run.excluded (h : IsSuccLimit β) (v : Run h conf A D R H M)
    (ord : D.val.IsOrdinal) (inj : InjectionTable A D R)
    (he : Mem e A) (hi : Mem i D) (r : RowAt R e i) (hn : ¬Mem e M) :
    ∃ d, Mem d M ∧ ∃ j, Mem j i ∧ RowAt R d j ∧ conf e d :=
  Classical.byContradiction (fun no => hn ((v.greedy h ord inj he hi r).mpr no))

theorem Run.independent (h : IsSuccLimit β) {α : Ordinal.{u}} (ha : α < β)
    (v : Run h conf A (point h ha) R H M) (inj : InjectionTable A (point h ha) R)
    (symm : ∀ e d, conf e d → conf d e)
    (he : Mem e M) (hd : Mem d M) (c : conf e d) : e = d := by
  obtain ⟨a, i, hi, ri, _⟩ := (v.mem_iff h).mp he
  obtain ⟨b, j, hj, rj, _⟩ := (v.mem_iff h).mp hd
  have oe := (v.greedy h (isOrdinal_toZFSet α) inj a hi ri).mp he
  have od := (v.greedy h (isOrdinal_toZFSet α) inj b hj rj).mp hd
  obtain ⟨k, hk, rfl⟩ := (cut_iff h ha.le i).mp hi
  obtain ⟨t, ht, rfl⟩ := (cut_iff h ha.le j).mp hj
  rcases lt_trichotomy k t with lt | eq | gt
  · exact (od ⟨e, he, _, (point_mem h _ _).mpr lt, ri, symm e d c⟩).elim
  · exact (inj.2 _ a _ b _ hi _ hj ri rj).mpr ((point_eq h _ _).mpr eq)
  · exact (oe ⟨d, hd, _, (point_mem h _ _).mpr gt, rj, c⟩).elim

end

end OrdinalRecursion.Greedy
