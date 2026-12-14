module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Columns
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Big
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.DecisionLaws
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Events
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Large

namespace OrdinalRecursion.Long.Labels

@[expose] public section

open Order Ordinal ZFSet

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β} {u : Input β}
    {j k y b q x a i U z : Obj β} {L : ObjRel4 β} {T : Ordinal.{u} → Ordinal.{u}}
    (t : Labels h l ρ) (d : Displays h)

theorem birth_cut (u : Input β) (y b : Obj β) :
    Cut (OrdinalRecursion.kappa β) (t.birth u y b) := by
  unfold birth lookup
  split
  · next p => exact p.choose_spec.1.1
  · have z : zeroObj h = (ops h).empty := Subtype.ext toZFSet_zero
    rw [← z]
    exact (cut_point h h.pos).mpr (kappa_limit h).pos

theorem eventBirth_cut (u : Input β) (k y b : Obj β) :
    Cut (OrdinalRecursion.kappa β) (t.eventBirth u k y b) := by
  unfold eventBirth branch
  split
  · exact t.birth_cut _ _ _
  · exact (cut_point h h.pos).mpr (kappa_limit h).pos

theorem default_large (live : Single.Live h (projectum β) L) (scale : RegularScale β T)
    (cs : Cut (projectum β) u.bound) (p : t.Declared u j k y b q x)
    (fin : t.Finishes k) (z i : Obj β) :
    Batch.Large h l L T z i j (t.defaultSet u k y b x) := by
  have cx := Cut.of_mem cs p.2.2.2.1
  have cb := Cut.of_mem cs p.2.1
  rcases fin with rfl | rfl
  · simp only [defaultSet, area, branch, Eval.tag_eq, t.region_one]
    simp only [OfNat.one_ne_ofNat, ↓reduceIte]
    exact large_row h l live scale cx cb ((cut_point h h.pos).mpr (projectum_limit h).pos) z i j
  · simp only [defaultSet, branch, ↓reduceIte]
    have b' : Cut (projectum β) (t.birth u y b) :=
      toZFSet_subset_toZFSet_iff.mpr (kappa_spec h).1 (t.birth_cut _ _ _)
    exact large_column h l live scale cx cb b' (t.col_cut _ _) z i j

theorem area_big_iff (tb : t.BigTable d L T z u.display u.bound u.big)
    (r : d.ReadSupport l u.display a U) (ma : Mem a u.bound) (mi : Mem i u.bound)
    (mk : Mem k u.bound) (mx : Mem x u.bound) (mb : Mem b u.bound) (mt : Mem u.time u.bound)
    (mr : Mem (t.eventBirth u k y b) u.bound) (mj : Mem j u.bound)
    (side : i = t.eventSide u k) :
    u.Big a i k x b u.time (t.eventBirth u k y b) j ↔
      Batch.Large h l L T z i j (meet U (t.area u k y b x)) := by
  subst i
  exact t.big_iff d tb r ma mi mk mx mb mt mr mj

theorem assigned_large (tb : t.BigTable d L T z u.display u.bound u.big)
    (tag : ∀ n, Mem (Eval.tag h n) u.bound) (mt : Mem u.time u.bound) (mj : Mem j u.bound)
    (mi : Mem i u.bound) (side : i = t.eventSide u k) (p : t.Declared u j k y b q x)
    (nf : ¬t.Finishes k) (r : d.ReadSupport l u.display q U) :
    Batch.Large h l L T z i j (meet U (t.area u k y b x)) := by
  have e : i = u.dst := by simpa only [eventSide, branch, nf, ↓reduceIte] using side
  rw [e] at mi ⊢
  have m : Mem (zeroObj h) u.bound := tag 0
  rcases p with ⟨my, mb, mq, mx, ⟨rfl, s⟩ | ⟨rfl, ⟨f, _⟩ | ⟨rfl, s⟩ | ⟨rfl, s⟩ | ⟨f, _⟩⟩⟩
  · have a := (t.big_iff d tb r mq mi (tag 0) mx m m m mj).mp s.2.2.1.2.2.2.2
    simpa only [area, t.region_zero] using a
  · exact (nf (.inl f)).elim
  · have a := (t.big_iff d tb r mq mi (tag 2) mx mb mt m mj).mp (t.hit_large tb.1 s)
    simpa [area, eventSide, Finishes, branch, Eval.tag_eq, t.region_two] using a
  · have a := (t.big_iff d tb r mq mi (tag 3) mx m mt m mj).mp s.2.2.2
    simpa only [area, t.region_three] using a
  · exact (nf (.inr f)).elim

end
end OrdinalRecursion.Long.Labels
