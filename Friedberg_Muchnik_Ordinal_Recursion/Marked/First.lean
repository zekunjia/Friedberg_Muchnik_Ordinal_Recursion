module

public import Friedberg_Muchnik_Ordinal_Recursion.Hull.Carrier
public import Friedberg_Muchnik_Ordinal_Recursion.Marked.Conditions
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.NativeTrace

namespace OrdinalRecursion.Marked

@[expose] public section

open Order Ordinal ZFSet OrderCode

universe u

variable {β ρ δ : Ordinal.{u}} {x G i a X D z : Obj β} {Γ : Type (u + 1)}
  {v : Scope Γ (Obj β)}

noncomputable def carrier (h : IsSuccLimit β) (l : CofBelow β) : Obj β :=
  ⟨S (projectum β), by
    rw [← C_eq_S (projectum_limit h)]
    exact (C_mem_S h).mpr (l.proper h)⟩

theorem subset_of (X x : Obj β) (t : ∀ u, Mem u X → Mem u x) : X.val ⊆ x.val :=
  fun _ m => t (objOfMem (y := X) m) m

theorem fields_at (h : IsSuccLimit β) (hr : MCardinal β ρ) (hb : ρ ≤ projectum β)
    (hd : IsSuccLimit δ) (lt : δ < ρ) (hx : Cut δ x)
    (q : Qualifies (Eval.tag h 2) x G i a X D) :
    i.val ∈ S ρ ∧ a.val ∈ S ρ ∧ X.val ∈ S ρ ∧ D.val ∈ S ρ := by
  have inside : x.val ∈ S δ := by
    obtain ⟨ν, t, e⟩ := mem_toZFSet_iff.mp hx
    rw [← e]
    exact (toZFSet_mem_S hd).mpr t
  have mark : (Eval.tag h 2).val ∈ S δ := (toZFSet_mem_S hd).mpr
    ((natCast_lt_omega0 2).trans_le (omega0_le_of_isSuccLimit hd))
  have b (Y : Obj β) (c : ∀ u, Mem u Y → Mem u x) : Y.val ∈ S ρ :=
    reflect_subset_of_le_projectum h (uniformization h) hr hb hd lt Y.property
      (fun _ m => (S_transitive δ).mem_trans (subset_of Y x c m) inside)
  exact ⟨S_mono lt.le ((S_transitive δ).mem_trans q.1 mark),
    S_mono lt.le ((S_transitive δ).mem_trans q.2.1 inside),
    b X q.2.2.1, b D q.2.2.2.1.1⟩

theorem fields (h : IsSuccLimit β) (l : CofBelow β) (hx : Cut (projectum β) x)
    (q : Qualifies (Eval.tag h 2) x G i a X D) :
    Mem i (carrier h l) ∧ Mem a (carrier h l) ∧ Mem X (carrier h l) ∧ Mem D (carrier h l) := by
  obtain ⟨ν, t, e⟩ := mem_toZFSet_iff.mp hx
  obtain ⟨δ, hδ, lt, om, mc⟩ := l.unbounded_cardinals h t
  exact fields_at h (projectum_mCardinal h (l.proper h)) le_rfl (mc.isSuccLimit h om)
    hδ (mem_toZFSet_iff.mpr ⟨ν, lt, e⟩) q

def Before (x y : Obj β) : Prop := ZFSet.pair x.val y.val ∈ graph β

def Any (h : IsSuccLimit β) (x G : Obj β) : Prop :=
  ∃ i a X D, Qualifies (Eval.tag h 2) x G i a X D

def First (h : IsSuccLimit β) (x G i a X D : Obj β) : Prop :=
  Qualifies (Eval.tag h 2) x G i a X D ∧
    ∀ j b Y E, Qualifies (Eval.tag h 2) x G j b Y E →
      Before (Eval.pairTriple i a X D) (Eval.pairTriple j b Y E)

theorem first_exists (h : IsSuccLimit β) (q : Any h x G) :
    ∃ i a X D, First h x G i a X D := by
  let p := fun t => ∃ i a X D, t = Eval.pairTriple i a X D ∧ Qualifies (Eval.tag h 2) x G i a X D
  obtain ⟨i, a, X, D, t⟩ := q
  obtain ⟨r, ⟨j, b, Y, E, rfl, v⟩, m⟩ := OrderCode.least h p ⟨_, i, a, X, D, rfl, t⟩
  exact ⟨j, b, Y, E, v, fun k z Z F g => m _ ⟨k, z, Z, F, rfl, g⟩⟩

theorem First.unique {h : IsSuccLimit β} {j b Y E : Obj β}
    (p : First h x G i a X D) (q : First h x G j b Y E) :
    (i = j ∧ a = b ∧ X = Y) ∧ D = E :=
  Eval.pairTriple_eq.mp
    (Subtype.ext ((graph_ordered β).antisymm (p.2 _ _ _ _ q.1) (q.2 _ _ _ _ p.1)))

theorem first_cut (h : IsSuccLimit β) :
    First h x (Decision.cut x G) i a X D ↔ First h x G i a X D := by
  simp only [First, qualifies_cut]

def Step (h : IsSuccLimit β) (x G z : Obj β) : Prop :=
  Cut (projectum β) x ∧ ((∃ i a X D, First h x G i a X D ∧ z = Eval.triple i a X) ∨
    ¬ Any h x G ∧ z = (ops h).empty)

theorem step_cut (h : IsSuccLimit β) :
    Step h x (Decision.cut x G) z ↔ Step h x G z := by
  simp only [Step, Any, first_cut, qualifies_cut]

theorem step_total (h : IsSuccLimit β) (l : CofBelow β) (hx : Cut (projectum β) x) (G : Obj β) :
    ∃ z, Mem z (carrier h l) ∧ Step h x G z := by
  by_cases t : Any h x G
  · obtain ⟨i, a, X, D, f⟩ := first_exists h t
    obtain ⟨hi, ha, he, _⟩ := fields h l hx f.1
    exact ⟨Eval.triple i a X, pair_mem_S hi (pair_mem_S ha he), hx, .inl ⟨i, a, X, D, f, rfl⟩⟩
  · exact ⟨(ops h).empty, empty_mem_S (projectum_limit h), hx, .inr ⟨t, rfl⟩⟩

theorem step_single {h : IsSuccLimit β} {u : Obj β} (p : Step h x G z) (q : Step h x G u) :
    z = u := by
  rcases p.2 with ⟨i, a, X, D, f, rfl⟩ | ⟨no, rfl⟩
  · rcases q.2 with ⟨j, b, Y, E, g, rfl⟩ | ⟨no, _⟩
    · obtain ⟨⟨rfl, rfl, rfl⟩, _⟩ := f.unique g
      rfl
    · exact (no ⟨i, a, X, D, f.1⟩).elim
  · rcases q.2 with ⟨j, b, Y, E, g, _⟩ | ⟨_, rfl⟩
    · exact (no ⟨j, b, Y, E, g.1⟩).elim
    · rfl

def Four (M : Obj β) (q : Obj β → Obj β → Obj β → Obj β → Prop) : Prop :=
  ∃ i, Mem i M ∧ ∃ a, Mem a M ∧ ∃ X, Mem X M ∧ ∃ D, Mem D M ∧ q i a X D

theorem four_bounded (M : Obj β) {q : Γ → Obj β → Obj β → Obj β → Obj β → Prop}
    (p : Bounded Mem (Bind (Bind (Bind (Bind v))))
      (fun w => q w.1.1.1.1 w.1.1.1.2 w.1.1.2 w.1.2 w.2)) :
    Bounded Mem v (fun w => Four M (q w)) :=
  (Term.param M).simple.bex ((Term.param M).simple.bex
    ((Term.param M).simple.bex ((Term.param M).simple.bex p)))

theorem four_iff (h : IsSuccLimit β) (l : CofBelow β) (hx : Cut (projectum β) x)
    (q : Obj β → Obj β → Obj β → Obj β → Prop)
    (test : ∀ i a X D, q i a X D → Qualifies (Eval.tag h 2) x G i a X D) :
    Four (carrier h l) q ↔ ∃ i a X D, q i a X D := by
  constructor
  · rintro ⟨i, _, a, _, X, _, D, _, t⟩
    exact ⟨i, a, X, D, t⟩
  · rintro ⟨i, a, X, D, t⟩
    obtain ⟨u, v, w, m⟩ := fields h l hx (test _ _ _ _ t)
    exact ⟨i, u, a, v, X, w, D, m, t⟩

def Wins (h : IsSuccLimit β) (l : CofBelow β) (x G i a X D : Obj β) : Prop :=
  Qualifies (Eval.tag h 2) x G i a X D ∧
    ¬ Four (carrier h l) (fun j b Y E => Qualifies (Eval.tag h 2) x G j b Y E ∧
      ZFSet.pair (Eval.pairTriple i a X D).val (Eval.pairTriple j b Y E).val ∉ graph (projectum β))

theorem wins_iff (h : IsSuccLimit β) (l : CofBelow β) (hx : Cut (projectum β) x) :
    Wins h l x G i a X D ↔ First h x G i a X D := by
  unfold Wins First
  apply and_congr_right
  intro _
  rw [four_iff h l hx _ (G := G) (fun _ _ _ _ t => t.1)]
  constructor
  · intro no j b Y E q
    exact graph_mono (projectum_le h) (not_not.mp fun bad => no ⟨j, b, Y, E, q, bad⟩)
  · rintro best ⟨j, b, Y, E, q, no⟩
    obtain ⟨hi, ha, he, hd⟩ := fields h l hx q
    apply no
    apply (graph_initial (projectum_le h)).previous _ (best _ _ _ _ q)
    exact (mem_domain_iff (projectum_limit h)).mpr
      (pair_mem_S (pair_mem_S hi (pair_mem_S ha he)) hd)

theorem wins_bounded (h : IsSuccLimit β) (l : CofBelow β)
    {x G i a X D : Γ → Obj β} (hx : Term v x) (hg : Term v G)
    (hi : Term v i) (ha : Term v a) (ht : Term v X) (hd : Term v D) :
    Bounded Mem v (fun w => Wins h l (x w) (G w) (i w) (a w) (X w) (D w)) := by
  let A : Obj β := ⟨graph (projectum β), graph_mem_S h (l.proper h)⟩
  have f := qualifies_bounded h (.param (Eval.tag h 2)) hx hg hi ha ht hd
  have t := Eval.simple_pair (Eval.simple_triple_of_terms hi ha ht) hd.simple
  have j := (Term.last (v := v)).lift.lift.lift
  have b := (Term.last (v := Bind v)).lift.lift
  have Y := (Term.last (v := Bind (Bind v))).lift
  have u := Eval.simple_pair (Eval.simple_triple_of_terms j b Y) Term.last.simple
  have m := (Eval.simple_pair t.lift.lift.lift.lift u).mem (Term.param A).simple
  have e := qualifies_bounded h (.param (Eval.tag h 2)) hx.lift.lift.lift.lift
    hg.lift.lift.lift.lift j b Y .last
  exact f.conj (four_bounded (carrier h l)
    (q := fun w j b Y E => Qualifies (Eval.tag h 2) (x w) (G w) j b Y E ∧
      ZFSet.pair (Eval.pairTriple (i w) (a w) (X w) (D w)).val
        (Eval.pairTriple j b Y E).val ∉ graph (projectum β))
    (e.conj m.neg)).neg

end
end OrdinalRecursion.Marked
