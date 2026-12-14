module

public import Friedberg_Muchnik_Ordinal_Recursion.AlephOmegaOneTable
public import Friedberg_Muchnik_Ordinal_Recursion.PairRegularTable

namespace OrdinalRecursion.AlephOmegaOne

@[expose] public section
open Ordinal Order
open Eval (simple_pair)
universe u

variable {Γ : Type (u+1)} {v : Scope Γ (Obj height.{u})}
  {t w i x d : Γ → Obj height.{u}}

theorem bounded_reads (a : Term v t) (b : Term v w) (c : Term v i) (e : Term v x) :
    Bounded Mem v (fun s => Reads (t s) (w s) (i s) (x s)) :=
  (simple_pair b.simple (simple_pair c.simple e.simple)).mem a.simple

theorem bounded_sub (a : Term v x) (b : Term v d) :
    Bounded Mem v (fun s => Sub (x s) (d s)) := .ball a (.mem .last b.lift)

theorem bounded_table (a : Term v d) (b : Term v t) :
    Bounded Mem v (fun s => Table (d s) (t s)) := by
  have x := Term.last (v := v)
  have y := Term.last (v := Bind v)
  have z := Term.last (v := Bind (Bind v))
  have f := b.lift.lift.lift.lift
  have g := bounded_reads f x.lift.lift.lift y.lift.lift z.lift
  have k := bounded_reads f x.lift.lift.lift y.lift.lift .last
  have r := bounded_reads b.lift.lift.lift x.lift.lift .last y.lift
  have s := bounded_reads b.lift.lift.lift y.lift .last x.lift.lift
  exact .conj (.ball (.param level) (.ball a.lift (.ball (.param level)
    (.ball (.param level) (g.implies (k.implies (.eq z.lift .last)))))))
    (.ball (.param level) (.ball (.param level)
      ((bounded_sub x.lift a.lift.lift).implies ((bounded_sub y a.lift.lift).implies
        (a.lift.lift.simple.bex (r.disj s))))))

structure Selection (F : Obj height.{u} → Obj height.{u} → Prop) : Prop where
  native : Native2 Mem F
  valid : ∀ d T, F d T → Table d T
  chosen : ∀ {γ : Ordinal.{u}} (hg : γ < ω₁), ∃! T, F (segment hg) T

theorem select (v : Constructible.{u}) : ∃ F, Selection.{u} F := by
  obtain ⟨F, f, g, h⟩ := uniformization limit Table (.matrix (bounded_table (.coord 0) (.coord 1)))
  exact ⟨F, f, g, fun hg => h _ (table_exists v hg)⟩

end
end OrdinalRecursion.AlephOmegaOne
