module

public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Given

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L : ObjRel4 β} {O : ObjRel4 β} {P : ObjRel4 β} {C A : ObjRel5 β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

open Decision TableCheck

theorem Names.at_index (e : Presentation E) (v : Names h l n G) (m : Mem j n) :
    ∃ X, Single.Prior E G j X := by
  obtain ⟨k, hk, a⟩ := v.2.2.1 _ m
  obtain ⟨X, b, _⟩ := e.total _ hk
  exact ⟨X, k, a, b⟩

theorem Names.prior (e : Presentation E) (v : Names h l n G)
    (p : Single.Prior E G j X) : Mem j n ∧ ∀ Y, Single.Prior E G j Y → X = Y := by
  obtain ⟨k, a, b⟩ := p
  refine ⟨(v.2.1.row a).1, ?_⟩
  rintro Y ⟨k', u, t⟩
  obtain rfl := v.2.2.2 _ _ _ a u
  exact e.list.single _ _ _ b t

theorem names_bounded (h : IsSuccLimit β) (l : CofBelow β) {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
    {f g : Γ → Obj β} (hn : Term v f) (hg : Term v g) :
    Bounded Mem v (fun w => Names h l (f w) (g w)) := by
  let p := projectumObj h l
  have i := (Term.last (v := v)).lift.lift
  have a := (Term.last (v := Bind v)).lift
  have b := Term.last (v := Bind (Bind v))
  have H := hg.lift.lift.lift
  have cut := Bounded.cut h ((kappa_spec h).1.trans (projectum_le h)) hn
  have shape := bounded_relationOn hn (.param p) hg
  have cov := covered_bounded hn (.param p) hg
  have one := Bounded.ball hn (Bounded.ball (.param p) (.ball (.param p)
    ((Bounded.rowAt H i a).implies ((Bounded.rowAt H i b).implies (.eq a b)))))
  refine (cut.conj (shape.conj (cov.conj one))).congr ?_
  intro w
  refine and_congr_right fun _ => and_congr_right fun c => and_congr_right fun _ => ?_
  exact ⟨fun u j a b r s => u j (c.row r).1 a (c.row r).2 b (c.row s).2 r s,
    fun u j _ a _ b _ => u j a b⟩

def Bounds (E : Obj β → Obj β → Prop) (T : Ordinal.{u} → Ordinal.{u}) (n G a : Obj β) : Prop :=
  Cut (projectum β) a ∧ Mem n a ∧ ∀ j X, Single.Prior E G j X →
    (Cut (projectum β) (capacity X) → Mem (capacity X) a) ∧
      ∀ χ, Graph (projectumCof β) T (rawIndex X) χ → Mem χ a

theorem bounds_bad (h : IsSuccLimit β) (l : CofBelow β)
    (e : Presentation E) (s : RegularScale β T) :
    Native3 Mem (fun n G a => ¬ Bounds E T n G a) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have args := @Term.coord (Obj β) 3
  have n := args 0
  have G := args 1
  have a := args 2
  have j := (Term.last (v := coords (α := Obj β) 3)).lift
  have X := Term.last (v := Bind (coords (α := Obj β) 3))
  have c := simple_field 2 (simple_fst X.simple)
  have i := simple_field 1 (simple_fst X.simple)
  have prior := (Single.prior_native e).apply G.lift.lift j X
  have small := (Bounded.cut h (projectum_le h) a).conj (Bounded.mem n a)
  have cnt := (cut_simple h (l.proper h) c).conj (c.mem a.lift.lift.simple).neg
  have value := (s.native.native.on_simple i.lift Term.last.simple).conj
    (.matrix (Bounded.mem .last a.lift.lift.lift).neg)
  refine ((SigmaOne.matrix small.neg).disj (prior.conj
    ((SigmaOne.matrix cnt).disj value.ex)).ex.ex).congr ?_
  intro w
  simp only [Bounds, capacity, rawIndex, not_and_or, not_forall, exists_prop, or_assoc]

def Dominates (T : Ordinal.{u} → Ordinal.{u}) (X a : Obj β) : Prop :=
  (¬Cut (projectum β) (capacity X) ∨ Mem (capacity X) a) ∧
    (¬Cut (projectumCof β) (rawIndex X) ∨ ∃ χ, Graph (projectumCof β) T (rawIndex X) χ ∧ Mem χ a)

theorem dominates_native (h : IsSuccLimit β) (l : CofBelow β) (s : RegularScale β T) :
    Native2 (@Mem β) (Dominates T) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have a := @Term.coord (Obj β) 2 1
  have X := @Term.coord (Obj β) 2 0
  have c := simple_field 2 (simple_fst X.simple)
  have i := simple_field 1 (simple_fst X.simple)
  have cap := (cut_simple h (l.proper h) c).neg.disj (c.mem a.simple)
  have idx := cut_simple h (l.2.trans (l.proper h)) i
  have scalar := (s.native.native.on_simple i.lift Term.last.simple).conj
    (.matrix (Bounded.mem .last a.lift))
  exact (SigmaOne.matrix cap).conj ((SigmaOne.matrix idx.neg).disj scalar.ex)

theorem dominates_exists (h : IsSuccLimit β) (s : RegularScale β T) (X : Obj β) :
    ∃ a, Cut (projectum β) a ∧ Dominates T X a := by
  obtain ⟨b, hb, bd⟩ : ∃ b < projectum β,
      Cut (projectum β) (capacity X) → (capacity X).val = b.toZFSet := by
    by_cases t : Cut (projectum β) (capacity X)
    · obtain ⟨b, hb, e⟩ := mem_toZFSet_iff.mp t
      exact ⟨b, hb, fun _ => e.symm⟩
    · exact ⟨_, (projectum_limit h).pos, fun a => (t a).elim⟩
  obtain ⟨c, hc, val⟩ : ∃ c < projectum β, Cut (projectumCof β) (rawIndex X) →
      ∃ χ, Graph (projectumCof β) T (rawIndex X) χ ∧ χ.val = c.toZFSet := by
    by_cases t : Cut (projectumCof β) (rawIndex X)
    · obtain ⟨i, hi, e⟩ := mem_toZFSet_iff.mp t
      exact ⟨T i, s.native.maps _ hi, fun _ =>
        ⟨point h ((s.native.maps _ hi).trans_le (projectum_le h)), ⟨i, hi, e, rfl⟩, rfl⟩⟩
    · exact ⟨_, (projectum_limit h).pos, fun a => (t a).elim⟩
  have small := (projectum_limit h).succ_lt (max_lt hb hc)
  refine ⟨point h (small.trans_le (projectum_le h)), (cut_point h _).mpr small,
    or_iff_not_imp_left.mpr ?_, or_iff_not_imp_left.mpr ?_⟩
  · intro m
    exact mem_toZFSet_iff.mpr ⟨b, lt_succ_iff.mpr (le_max_left _ _), (bd (not_not.mp m)).symm⟩
  · intro m
    obtain ⟨χ, e, g⟩ := val (not_not.mp m)
    exact ⟨χ, e, mem_toZFSet_iff.mpr ⟨c, lt_succ_iff.mpr (le_max_right _ _), g.symm⟩⟩

theorem bounds_exists (h : IsSuccLimit β) (e : Presentation E) (s : RegularScale β T)
    (v : Names h l n G) : ∃ a, Bounds E T n G a := by
  have hp := l.proper h
  have hκ := (kappa_spec h).1
  obtain ⟨δ, hδ, rfl⟩ := (cut_iff h (hκ.trans hp.le) n).mp v.1
  let A := fun j a => Cut δ j ∧ Cut (projectum β) a ∧
    ∃ X, Single.Prior E G j X ∧ Dominates T X a
  have na : Native2 Mem A := by
    have q := @Term.coord (Obj β) 2
    have prior := (Single.prior_native e).apply (.param G) (q 0).lift .last
    exact (SigmaOne.matrix (Bounded.cut h (hδ.le.trans (hκ.trans hp.le)) (q 0))).conj
      ((SigmaOne.matrix (Bounded.cut h hp.le (q 1))).conj
        (prior.conj ((dominates_native h l s).apply .last (q 1).lift)).ex)
  have all (j) (hj : Cut δ j) : ∃ a, A j a := by
    obtain ⟨X, x⟩ := v.at_index e hj
    obtain ⟨a, t, u⟩ := dominates_exists h s X
    exact ⟨a, hj, t, X, x, u⟩
  obtain ⟨b, hb, bd⟩ := Single.bounded_witnesses h (hδ.trans_le (kappa_le h)) na
    (fun _ _ t => t.1) (fun _ _ t => t.2.1) all
  obtain ⟨k, hk, rfl⟩ := (cut_iff h hp.le b).mp hb
  have lt := max_lt ((projectum_limit h).succ_lt (hδ.trans_le hκ)) hk
  refine ⟨point h (lt.trans hp), (cut_point h _).mpr lt, (point_mem h _ _).mpr
    ((lt_succ _).trans_le (le_max_left _ _)), ?_⟩
  intro j X prior
  obtain ⟨hj, one⟩ := v.prior e prior
  obtain ⟨a, ⟨_, _, Y, y, c, i⟩, m⟩ := bd j hj
  obtain rfl := one Y y
  have sub : a.val ⊆ (max (succ δ) k).toZFSet :=
    fun _ t => toZFSet_subset_toZFSet_iff.mpr (le_max_right _ _)
      ((isOrdinal_toZFSet _).isTransitive.mem_trans t m)
  refine ⟨fun x => sub (c.resolve_left (not_not.mpr x)), ?_⟩
  rintro χ g
  have hc : Cut (projectumCof β) (rawIndex X) := by
    obtain ⟨_, lt, eq, _⟩ := g
    exact mem_toZFSet_iff.mpr ⟨_, lt, eq⟩
  obtain ⟨_, a, t⟩ := i.resolve_left (not_not.mpr hc)
  obtain rfl := Graph.right_unique a g
  exact sub t

end

end OrdinalRecursion.Batch
