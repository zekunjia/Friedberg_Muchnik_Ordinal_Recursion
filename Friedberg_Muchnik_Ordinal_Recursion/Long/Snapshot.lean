module

public import Friedberg_Muchnik_Ordinal_Recursion.Definability.Lookup
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Input
public import Friedberg_Muchnik_Ordinal_Recursion.Short.Syntax

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule High Eval

universe u

variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}

structure Snapshot (β : Ordinal.{u}) where
  src : Obj β
  dst : Obj β
  primary : Obj β
  reserve : Obj β
  index : Obj β
  column : Obj β
  visits : Obj β
  births : Obj β
  candidates : Obj β
  selections : Obj β
  assignments : Obj β
  closures : Obj β

namespace Snapshot

variable {U : Γ → Snapshot β} {X Y B Q : Γ → Obj β}

noncomputable def pack (u : Snapshot β) : Obj β :=
  let a := Input.group u.src u.dst u.primary u.reserve
  let b := Input.group u.index u.column u.visits u.births
  let c := Input.group u.candidates u.selections u.assignments u.closures
  Eval.triple a b c

noncomputable def unpack (x : Obj β) : Snapshot β :=
  let a := fst x
  let b := fst (snd x)
  let c := snd (snd x)
  ⟨fst (fst a), snd (fst a), fst (snd a), snd (snd a),
   fst (fst b), snd (fst b), fst (snd b), snd (snd b),
   fst (fst c), snd (fst c), fst (snd c), snd (snd c)⟩

@[simp] theorem unpack_pack (u : Snapshot β) : unpack u.pack = u := by
  simp only [unpack, pack, Eval.triple, Input.group, fst_pair, snd_pair]

structure SimpleFields (v : Scope Γ (Obj β)) (U : Γ → Snapshot β) : Prop where
  src : Simple v (fun w => (U w).src)
  dst : Simple v (fun w => (U w).dst)
  primary : Simple v (fun w => (U w).primary)
  reserve : Simple v (fun w => (U w).reserve)
  index : Simple v (fun w => (U w).index)
  column : Simple v (fun w => (U w).column)
  visits : Simple v (fun w => (U w).visits)
  births : Simple v (fun w => (U w).births)
  candidates : Simple v (fun w => (U w).candidates)
  selections : Simple v (fun w => (U w).selections)
  assignments : Simple v (fun w => (U w).assignments)
  closures : Simple v (fun w => (U w).closures)

theorem simple_unpack (x : Simple v X) : SimpleFields v (fun w => unpack (X w)) := by
  have a := simple_fst x
  have b := simple_fst (simple_snd x)
  have c := simple_snd (simple_snd x)
  exact ⟨simple_fst (simple_fst a), simple_snd (simple_fst a), simple_fst (simple_snd a),
    simple_snd (simple_snd a), simple_fst (simple_fst b), simple_snd (simple_fst b),
    simple_fst (simple_snd b), simple_snd (simple_snd b), simple_fst (simple_fst c),
    simple_snd (simple_fst c), simple_fst (simple_snd c), simple_snd (simple_snd c)⟩

def Visited (u : Snapshot β) (y b : Obj β) : Prop := RowAt u.visits (Eval.pair y b) b
def Birth (u : Snapshot β) (y b r : Obj β) : Prop := RowAt u.births (Eval.pair y b) r
def Candidate (u : Snapshot β) (y b q : Obj β) : Prop := RowAt u.candidates (Eval.pair y b) q
def Chosen (u : Snapshot β) (y b q : Obj β) : Prop := RowAt u.selections (Eval.pair y b) q
def Assigned (u : Snapshot β) (y b q : Obj β) : Prop := RowAt u.assignments (Eval.pair y b) q
def Closed (u : Snapshot β) (y : Obj β) : Prop := RowAt u.closures (Eval.pair y y) y

namespace SimpleFields

variable (a : SimpleFields v U)

theorem lift (a : SimpleFields v U) : SimpleFields (Bind v) (fun w => U w.1) :=
  ⟨a.src.lift, a.dst.lift, a.primary.lift, a.reserve.lift, a.index.lift, a.column.lift,
    a.visits.lift, a.births.lift, a.candidates.lift, a.selections.lift,
    a.assignments.lift, a.closures.lift⟩

include a

theorem pack : Simple v (fun w => (U w).pack) :=
  Eval.simple_triple (simple_pair (simple_pair a.src a.dst) (simple_pair a.primary a.reserve))
    (simple_pair (simple_pair a.index a.column) (simple_pair a.visits a.births))
    (simple_pair (simple_pair a.candidates a.selections) (simple_pair a.assignments a.closures))

theorem visited (hy : Simple v Y) (hb : Simple v B) :
    Bounded Mem v (fun w => (U w).Visited (Y w) (B w)) :=
  Short.simple_row a.visits (simple_pair hy hb) hb

theorem birth (hy : Simple v Y) (hb : Simple v B) (hr : Simple v Q) :
    Bounded Mem v (fun w => (U w).Birth (Y w) (B w) (Q w)) :=
  Short.simple_row a.births (simple_pair hy hb) hr

theorem candidate (hy : Simple v Y) (hb : Simple v B) (hq : Simple v Q) :
    Bounded Mem v (fun w => (U w).Candidate (Y w) (B w) (Q w)) :=
  Short.simple_row a.candidates (simple_pair hy hb) hq

theorem chosen (hy : Simple v Y) (hb : Simple v B) (hq : Simple v Q) :
    Bounded Mem v (fun w => (U w).Chosen (Y w) (B w) (Q w)) :=
  Short.simple_row a.selections (simple_pair hy hb) hq

theorem assigned (hy : Simple v Y) (hb : Simple v B) (hq : Simple v Q) :
    Bounded Mem v (fun w => (U w).Assigned (Y w) (B w) (Q w)) :=
  Short.simple_row a.assignments (simple_pair hy hb) hq

theorem closed (hy : Simple v Y) : Bounded Mem v (fun w => (U w).Closed (Y w)) :=
  Short.simple_row a.closures (simple_pair hy hy) hy

end SimpleFields
end Snapshot

noncomputable def prior (h : IsSuccLimit β) (l : CofBelow β) (G r : Obj β) : Snapshot β :=
  Snapshot.unpack (lookup h (pool h l) fun v => RowAt G r v)

theorem simple_prior (h : IsSuccLimit β) (l : CofBelow β) {G R : Γ → Obj β}
    (g : Simple v G) (r : Simple v R) :
    Snapshot.SimpleFields v (fun w => prior h l (G w) (R w)) :=
  Snapshot.simple_unpack (Simple.lookup h (Term.param (pool h l)).simple
    (Short.simple_row g.lift r.lift Term.last.simple))

end
end OrdinalRecursion.Long
