module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Syntax

@[expose] public section

namespace OrdinalRecursion.Short

open Order Ordinal ZFSet Schedule Single High Pairing

universe u
variable {β : Ordinal.{u}} (h : IsSuccLimit β) (l : CofBelow β)

noncomputable def width (n : StrictCofinalityIndex β) : StrictCofinalityIndex β :=
  (stageClock h l).pair (next h n) (next h n)

def WidthAt (n u : Obj β) : Prop :=
  ∃ v, Mem v (domain h l) ∧ SuccessorGraph n v ∧ Reads (kappa β) u v v

theorem width_iff (n : StrictCofinalityIndex β) (u : Obj β) :
    WidthAt h l (obj h n) u ↔ u = obj h (width h l n) := by
  have d := (reads_at h l (width h l n) (next h n) (next h n)).2 rfl
  constructor
  · rintro ⟨v, hv, s, p⟩
    obtain ⟨t, rfl⟩ := (in_domain h l).1 hv
    obtain rfl := (successor_at h n t).1 s
    exact p.unique d
  · rintro rfl
    exact ⟨_, in_dom h l _, (successor_at h n _).2 rfl, d⟩

theorem width_room {t n : StrictCofinalityIndex β} (tn : t ≤ n) (i : Bool) :
    ∃ j, Mem j (obj h (width h l n)) ∧ Reads (kappa β) j (obj h t) (boolObj h i) := by
  let b := if i then next h (start h) else start h
  have eq : boolObj h i = obj h b := by cases i <;> rfl
  have nt : start h ≤ n := (show (0 : Ordinal.{u}) ≤ n.val from zero_le)
  have bu : b ≤ next h n := by
    unfold b
    split
    · exact succ_le_succ (show (0 : Ordinal.{u}) ≤ n.val from nt)
    · exact nt.trans (next_gt h n).le
  have p := clock_laws (kappa_limit h) (kappa_closed h l)
  have z := tn.trans_lt (next_gt h n)
  refine ⟨_, (obj_mem h _ _).2 ?_, eq.symm ▸ (reads_at h l _ t b).2 rfl⟩
  apply (p.precedes _ _ _ _).2
  rw [max_self]
  exact ((max_le z.le bu).lt_or_eq).imp_right fun e => ⟨e, .inl z⟩

def Protect (m i r : Obj β) : Prop :=
  visiting m = oneObj h ∧ sending m = oneObj h ∧ side m = i ∧
    High.tripleTail m = domain h l ∧ Mem (marker m) r

def Wanted (n G i r j b t : Obj β) : Prop :=
  ∃ x, Mem x n ∧ ∃ m, Mem m (pool h l) ∧ RowAt G x m ∧
    ((Reads (kappa β) j x (zeroObj h) ∧ b = smallKey m ∧ t = zeroObj h) ∨
      (Reads (kappa β) j x (oneObj h) ∧ Protect h l m i r ∧ b = support m ∧ t = High.field 1 m))

noncomputable def timeSet : Obj β := point h (l.1.trans (l.proper h))

def Entry (n G i r a j b t : Obj β) : Prop :=
  Wanted h l n G i r j b t ∨
    ((¬∃ x, Mem x (projectumObj h l) ∧ ∃ y, Mem y (timeSet h l) ∧ Wanted h l n G i r j x y) ∧
      b = a ∧ t = zeroObj h)

section
variable {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {x g i r a j b t z : Γ → Obj β}

theorem protect_test (hx : Term v x) (hi : Term v i) (hr : Term v r) :
    Bounded Mem v (fun w => Protect h l (x w) (i w) (r w)) := by
  unfold Protect visiting sending side High.tripleTail marker
  fm_bound

theorem wanted_test (hn : Term v x) (hg : Term v g) (hi : Term v i) (hr : Term v r)
    (hj : Term v j) (hb : Term v b) (ht : Term v t) :
    Bounded Mem v (fun w => Wanted h l (x w) (g w) (i w) (r w) (j w) (b w) (t w)) := by
  have s := Term.last (v := v)
  have q := Term.last (v := Bind v)
  have a := bounded_reads h (kappa_mCardinal h l).1 hj.lift.lift s.lift (.param (zeroObj h))
  have c := bounded_reads h (kappa_mCardinal h l).1 hj.lift.lift s.lift (.param (oneObj h))
  have b' := simple_fst q.simple
  have K := simple_fst (simple_fst (simple_fst b'))
  have U := simple_snd (simple_snd (simple_snd b'))
  have T := simple_fst (simple_snd q.simple)
  have p := a.conj ((hb.lift.lift.simple.eq K).conj (.eq ht.lift.lift (.param (zeroObj h))))
  have u := c.conj ((protect_test h l q hi.lift.lift hr.lift.lift).conj
    ((hb.lift.lift.simple.eq U).conj (ht.lift.lift.simple.eq T)))
  exact hn.simple.bex ((Term.param (pool h l)).simple.bex
    ((Bounded.rowAt hg.lift.lift s.lift q).conj (p.disj u)))

theorem entry_test (hn : Term v x) (hg : Term v g) (hi : Term v i) (hr : Term v r)
    (ha : Term v a) (hj : Term v j) (hb : Term v b) (ht : Term v t) :
    Bounded Mem v (fun w => Entry h l (x w) (g w) (i w) (r w) (a w) (j w) (b w) (t w)) := by
  have no := ((Term.param (projectumObj h l)).simple.bex ((Term.param (timeSet h l)).simple.bex
    (wanted_test h l hn.lift.lift hg.lift.lift hi.lift.lift hr.lift.lift hj.lift.lift
      (Term.last (v := v)).lift .last))).neg
  exact (wanted_test h l hn hg hi hr hj hb ht).disj
    (no.conj ((Bounded.eq hb ha).conj (.eq ht (.param (zeroObj h)))))

end

end OrdinalRecursion.Short
