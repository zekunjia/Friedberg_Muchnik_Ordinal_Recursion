module

public import Friedberg_Muchnik_Ordinal_Recursion.LongArchive

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule High

universe u

variable {β ρ : Ordinal.{u}} {Γ : Type (u+1)} {v : Scope Γ (Obj β)}
  (h : IsSuccLimit β) (l : CofBelow β) {N G W X : Γ → Obj β}
  {n g w r z : Obj β}

def ColumnValue (n G w r z : Obj β) : Prop :=
  (Mem r n ∧ z = (prior h l G r).column) ∨ (r = n ∧ z = w)

noncomputable def columns (n G w : Obj β) : Obj β :=
  select h (productObj (domain h l) (cap h l)) fun x => ColumnValue h l n G w (fst x) (snd x)

theorem column_test (hn : Simple v N) (hg : Simple v G) (hw : Simple v W) (x : Simple v X) :
    Bounded Mem v (fun a => ColumnValue h l (N a) (G a) (W a) (fst (X a)) (snd (X a))) := by
  have r := simple_fst x
  have z := simple_snd x
  exact ((r.mem hn).conj (z.eq (simple_prior h l hg r).column)).disj ((r.eq hn).conj (z.eq hw))

theorem simple_columns (hn : Simple v N) (hg : Simple v G) (hw : Simple v W) :
    Simple v (fun a => columns h l (N a) (G a) (W a)) :=
  simple_select h (P := fun a x => ColumnValue h l (N a) (G a) (W a) (fst x) (snd x))
    (Term.param _).simple (column_test h l hn.lift hg.lift hw.lift Term.last.simple)

theorem row_columns : RowAt (columns h l n g w) r z ↔
    Cut (OrdinalRecursion.kappa β) r ∧ Cut (projectum β) z ∧ ColumnValue h l n g w r z := by
  have e : orderedObj r z = Eval.pair r z := Subtype.ext (orderedObj_val _ _)
  rw [RowAt, e, columns, mem_select h _ (P := fun x => ColumnValue h l n g w (fst x) (snd x))
    (column_test h l (Term.param _).simple (Term.param _).simple (Term.param _).simple
      (Term.coord 0).simple)]
  have d : Mem (Eval.pair r z) (productObj (domain h l) (cap h l)) ↔
      Mem r (domain h l) ∧ Mem z (cap h l) := by
    change ZFSet.pair r.val z.val ∈ ZFSet.prod (domain h l).val (cap h l).val ↔ _
    exact ZFSet.pair_mem_prod
  rw [d, fst_pair, snd_pair, and_assoc]
  exact Iff.rfl

theorem column_now (cn : Cut (OrdinalRecursion.kappa β) n) (cw : Cut (projectum β) w) :
    RowAt (columns h l n g w) n z ↔ z = w := by
  rw [row_columns]
  constructor
  · rintro ⟨_, _, ⟨e, _⟩ | ⟨_, e⟩⟩
    · exact (irreflexive _ e).elim
    · exact e
  · rintro rfl
    exact ⟨cn, cw, .inr ⟨rfl, rfl⟩⟩

theorem column_before (cr : Cut (OrdinalRecursion.kappa β) r) (lt : Mem r n)
    (cw : Cut (projectum β) (prior h l g r).column) :
    RowAt (columns h l n g w) r z ↔ z = (prior h l g r).column := by
  rw [row_columns]
  constructor
  · rintro ⟨_, _, ⟨_, e⟩ | ⟨rfl, _⟩⟩
    · exact e
    · exact (irreflexive _ lt).elim
  · rintro rfl
    exact ⟨cr, cw, .inl ⟨lt, rfl⟩⟩

namespace Labels

variable {h l} (t : Labels h l ρ) {u : Input β}

theorem col_now (d : u.columns = columns h l n g w) (cn : Cut (OrdinalRecursion.kappa β) n)
    (cw : Cut (projectum β) w) : t.col u n = w := by
  unfold col
  rw [d]
  exact lookup_eq h cw ((column_now h l cn cw).mpr rfl)
    (fun _ _ e => (column_now h l cn cw).mp e)

theorem col_before (d : u.columns = columns h l n g w) (cr : Cut (OrdinalRecursion.kappa β) r)
    (lt : Mem r n) (cw : Cut (projectum β) (prior h l g r).column) :
    t.col u r = (prior h l g r).column := by
  unfold col
  rw [d]
  exact lookup_eq h cw ((column_before h l cr lt cw).mpr rfl)
    (fun _ _ e => (column_before h l cr lt cw).mp e)

theorem col_cut (u : Input β) (r : Obj β) : Cut (projectum β) (t.col u r) :=
  lookup_cut h l _

end Labels
end
end OrdinalRecursion.Long
