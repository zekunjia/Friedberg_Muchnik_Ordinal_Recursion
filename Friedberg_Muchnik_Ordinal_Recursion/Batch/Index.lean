module

public import Friedberg_Muchnik_Ordinal_Recursion.Scale.Regularity

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L : ObjRel4 β} {O : ObjRel4 β} {P : ObjRel4 β} {C A : ObjRel5 β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

def Above (k b g χ : Obj β) := Mem k χ ∧ Mem b χ ∧ Mem g χ

noncomputable def alternative (h : IsSuccLimit β) (j : Obj β) :=
  if projectumCof β < theta β then j else zeroObj h

def Index (h : IsSuccLimit β) (T : Ordinal.{u} → Ordinal.{u}) (k b g r χ : Obj β) : Prop :=
  ∃ j M, r = alternative h j ∧ Graph (projectumCof β) T j χ ∧ Above k b g χ ∧ Scale.Initial T j M ∧
    ∀ i, Mem i j → ∀ c, Cut (projectum β) c → RowAt M i c → ¬Above k b g c

variable {g : Obj β} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {m f q c : Γ → Obj β}

theorem simple_alternative (h : IsSuccLimit β) (hm : Simple v m) :
    Simple v (fun w => alternative h (m w)) := by
  by_cases t : projectumCof β < theta β
  · simp only [alternative, t, ↓reduceIte]
    exact hm
  · simp only [alternative, t, ↓reduceIte]
    exact (Term.param _).simple

theorem bounded_above (hm : Term v m) (hf : Term v f) (hq : Term v q) (hc : Term v c) :
    Bounded Mem v (fun w => Above (m w) (f w) (q w) (c w)) :=
  (Bounded.mem hm hc).conj ((Bounded.mem hf hc).conj (.mem hq hc))

theorem index_native (h : IsSuccLimit β) (l : CofBelow β) (s : RegularScale β T) :
    Native5 Mem (Index h T) := by
  have p := @Term.coord (Obj β) 5
  have j := (Term.last (v := coords (α := Obj β) 5)).lift
  have M := Term.last (v := Bind (coords (α := Obj β) 5))
  have k := (p 0).lift.lift
  have b := (p 1).lift.lift
  have g := (p 2).lift.lift
  have χ := (p 4).lift.lift
  have eq := (p 3).lift.lift.simple.eq (simple_alternative h j.simple)
  have i := Term.last (v := Bind (Bind (coords (α := Obj β) 5)))
  have first := Bounded.ball j (.ball (.param (point h (l.proper h)))
    ((Bounded.rowAt M.lift.lift i.lift .last).implies
      (bounded_above k.lift.lift b.lift.lift g.lift.lift .last).neg))
  exact ((SigmaOne.matrix eq).conj ((s.native.native.apply j χ).conj
    ((SigmaOne.matrix (bounded_above k b g χ)).conj
      ((s.prefixes.apply j M).conj (SigmaOne.matrix first))))).ex.ex

theorem index_exists (h : IsSuccLimit β) (s : RegularScale β T)
    (hk : Cut (projectum β) k) (hb : Cut (projectum β) b) (hg : Cut (projectum β) g) :
    ∃ r χ, Index h T k b g r χ := by
  have hp := projectum_le h
  obtain ⟨a, ha, rfl⟩ := (cut_iff h hp k).mp hk
  obtain ⟨c, hc, rfl⟩ := (cut_iff h hp b).mp hb
  obtain ⟨e, he, rfl⟩ := (cut_iff h hp g).mp hg
  let S := {j | j < projectumCof β ∧ max (max a c) e < T j}
  obtain ⟨i, hi, le⟩ := s.cofinal _ ((projectum_limit h).succ_lt (max_lt (max_lt ha hc) he))
  let j := sInf S
  have m : j ∈ S := csInf_mem ⟨i, hi, succ_le_iff.mp le⟩
  let J := point h (m.1.trans_le s.native.dom)
  let χ := point h ((s.native.maps j m.1).trans_le hp)
  obtain ⟨M, p, _⟩ := s.total J ((cut_point h _).mpr m.1)
  obtain ⟨f, v⟩ := max_lt_iff.mp m.2
  obtain ⟨u, t⟩ := max_lt_iff.mp f
  refine ⟨alternative h J, χ, J, M, rfl, ⟨j, m.1, rfl, rfl⟩, ⟨(point_mem h _ _).mpr u,
    (point_mem h _ _).mpr t, (point_mem h _ _).mpr v⟩, p, ?_⟩
  intro x hx y _ r g
  obtain ⟨o, ho, rfl⟩ := (cut_iff h (m.1.le.trans s.native.dom) x).mp hx
  obtain ⟨q, hq, eq, ey⟩ := ((Scale.exact_row p.2).mp r).2
  have oq : q = o := toZFSet_injective eq
  subst q
  have yy : y = point h ((s.native.maps o hq).trans_le hp) := Subtype.ext ey.symm
  subst y
  exact ho.not_ge (csInf_le (s := S) ⟨0, fun _ _ => zero_le⟩ ⟨hq,
    max_lt (max_lt ((point_mem h _ _).mp g.1) ((point_mem h _ _).mp g.2.1))
      ((point_mem h _ _).mp g.2.2)⟩)

theorem Index.minimal (s : RegularScale β T) {j M t a : Obj β}
    (p : Scale.Initial T j M)
    (first : ∀ i, Mem i j → ∀ c, Cut (projectum β) c → RowAt M i c → ¬Above k b g c)
    (atT : Graph (projectumCof β) T t a) (big : Above k b g a) : ¬Mem t j := by
  intro lt
  obtain ⟨i, hi, _, eq⟩ := id atT
  have ca : Cut (projectum β) a := mem_toZFSet_iff.mpr ⟨_, s.native.maps i hi, eq⟩
  have m : Mem t (Scale.step j) := mem_insert_iff.mpr (.inr lt)
  exact first t lt a ca ((Scale.exact_row p.2).mpr ⟨m, atT⟩) big

theorem Index.unique (s : RegularScale β T) {r' χ' : Obj β}
    (p : Index h T k b g r χ) (q : Index h T k b g r' χ') : r = r' ∧ χ = χ' := by
  obtain ⟨j, M, rfl, u, w, a, f⟩ := p
  obtain ⟨i, N, rfl, v, t, c, e⟩ := q
  have neq := Index.minimal s a f v t
  have ne := Index.minimal s c e u w
  obtain ⟨o, _, rfl⟩ := (cut_iff h s.native.dom j).mp a.1
  obtain ⟨p, _, rfl⟩ := (cut_iff h s.native.dom i).mp c.1
  rw [point_mem] at ne neq
  obtain rfl := le_antisymm (le_of_not_gt neq) (le_of_not_gt ne)
  exact ⟨rfl, Graph.right_unique u v⟩

theorem Index.facts (s : RegularScale β T) (p : Index h T k b g r χ) :
    Cut (projectumCof β) r ∧ (theta β ≤ projectumCof β → r = zeroObj h) ∧
      (projectumCof β < theta β → Graph (projectumCof β) T r χ) ∧ Above k b g χ ∧
      ∃ i, ∃ hi : i < projectumCof β,
        χ = point h ((s.native.maps i hi).trans_le (projectum_le h)) := by
  obtain ⟨j, _, rfl, v, t, c, _⟩ := p
  refine ⟨?_, ?_, ?_, t, ?_⟩
  · by_cases lt : projectumCof β < theta β
    · rw [alternative, ite_eq_left lt]
      exact c.1
    · rw [alternative, ite_eq_right lt]
      exact (cut_point h _).mpr (projectumCof_limit h).pos
  · intro le
    rw [alternative, ite_eq_right (not_lt.mpr le)]
  · intro lt
    rw [alternative, ite_eq_left lt]
    exact v
  · obtain ⟨i, hi, _, e⟩ := v
    exact ⟨i, hi, Subtype.ext e.symm⟩

end

end OrdinalRecursion.Batch
