module

public import Friedberg_Muchnik_Ordinal_Recursion.CheckingOrder
public import Friedberg_Muchnik_Ordinal_Recursion.CheckingLists
public import Friedberg_Muchnik_Ordinal_Recursion.PairRecursion

namespace OrdinalRecursion.Marked

@[expose] public section

open Order Ordinal ZFSet Hull TestCode

universe u

variable {β : Ordinal.{u}} {n : ℕ} {H : Set (Obj β)} {Γ : Type (u+1)}
  {v : Scope Γ (Obj β)}

noncomputable def meet (X u : Obj β) : Obj β :=
  ⟨X.val \ (X.val \ u.val), (S_rudClosed β).diff X.property
    ((S_rudClosed β).diff X.property u.property)⟩

theorem mem_meet {x X u : Obj β} : Mem x (meet X u) ↔ Mem x X ∧ Mem x u := by
  simp only [Mem, meet, mem_sdiff]
  tauto

noncomputable def triple (i a X : Obj β) : Obj β := Eval.pair i (Eval.pair a X)

noncomputable def pack (i a X D : Obj β) : Obj β := Eval.pair (triple i a X) D

theorem pack_eq {i a X D j b Y E : Obj β} :
    pack i a X D = pack j b Y E ↔ (i = j ∧ a = b ∧ X = Y) ∧ D = E := by
  simp only [pack, triple, Eval.pair_eq]

def ClubIn (x D : Obj β) : Prop :=
  (∀ u, Mem u D → Mem u x) ∧
  (∀ u, Mem u x → ∃ z, Mem z D ∧ Mem u z) ∧
  ∀ u, Mem u x → ((∃ r, Mem r u) ∧
    ∀ r, Mem r u → ∃ z, Mem z D ∧ Mem z u ∧ Mem r z) → Mem u D

def Qualifies (I x G i a X D : Obj β) : Prop :=
  Mem i I ∧ Mem a x ∧ (∀ u, Mem u X → Mem u x) ∧ ClubIn x D ∧
    ∀ u, Mem u D → ¬ RowAt G u (triple i a (meet X u))

def clubCode : RudExpr 2 :=
  both (allIn (.var 1) (belongs (.var 0) (.var 1)))
    (both (allIn (.var 0) (.bUnion (.var 2) (belongs (.var 1) (.var 0))))
      (allIn (.var 0) (imp (both (.bUnion (.var 0) (equal (.var 0) (.var 0)))
        (allIn (.var 0) (.bUnion (.var 3)
          (both (belongs (.var 0) (.var 2)) (belongs (.var 1) (.var 0))))))
        (belongs (.var 0) (.var 2)))))

theorem pass_club (v : Fin 2 → Obj β) : Pass clubCode v ↔ ClubIn (v 0) (v 1) := by
  simp only [clubCode, pass_both, pass_all, pass_belongs, pass_exists, pass_imp, pass_equal,
    and_true, eval_var]
  rfl

def missCode : RudExpr 5 :=
  allIn (.var 4) (TestCode.neg (row (.var 1) (.var 0)
    (.orderedPair (.var 2) (.orderedPair (.var 3)
      (.diff (.var 4) (.diff (.var 4) (.var 0)))))))

theorem ordered_eval {p q : RudExpr n} (v : Fin n → Obj β) :
    (p.orderedPair q).evalObj v = Eval.pair (p.evalObj v) (q.evalObj v) :=
  Subtype.ext (RudExpr.eval_orderedPair _ _ _)

theorem pass_miss (v : Fin 5 → Obj β) : Pass missCode v ↔
    ∀ u, Mem u (v 4) → ¬ RowAt (v 0) u (triple (v 1) (v 2) (meet (v 3) u)) := by
  simp only [missCode, pass_all, pass_neg, pass_row, ordered_eval, eval_var]
  rfl

theorem pass_bounded (h : IsSuccLimit β) (e : RudExpr n) {w : Γ → Fin n → Obj β}
    (hs : ∀ i, Simple v (fun a => w a i)) :
    Bounded Mem v (fun a => Pass e (w a)) := by
  apply ((e.simple hs).eq (Term.param (ops h).empty).simple).neg.congr
  intro a
  exact not_congr ⟨fun t => congrArg Subtype.val t, fun t => Subtype.ext t⟩

theorem miss_bounded (h : IsSuccLimit β) {G i a X D : Γ → Obj β} (hg : Term v G)
    (hi : Term v i) (ha : Term v a) (hx : Term v X) (hd : Term v D) :
    Bounded Mem v (fun w => ∀ u, Mem u (D w) →
      ¬ RowAt (G w) u (triple (i w) (a w) (meet (X w) u))) := by
  let w := fun z => ![G z, i z, a z, X z, D z]
  refine (pass_bounded h missCode (w := w) ?_).congr (fun z => pass_miss (w z))
  intro j
  refine Fin.cases hg.simple (fun k => ?_) j
  refine Fin.cases hi.simple (fun l => ?_) k
  refine Fin.cases ha.simple (fun m => ?_) l
  refine Fin.cases hx.simple (fun r => ?_) m
  exact Fin.cases hd.simple (fun t => Fin.elim0 t) r

theorem club_bounded (h : IsSuccLimit β) {x D : Γ → Obj β} (hx : Term v x) (hd : Term v D) :
    Bounded Mem v (fun w => ClubIn (x w) (D w)) := by
  let w := fun z => ![x z, D z]
  refine (pass_bounded h clubCode (w := w) ?_).congr (fun z => pass_club (w z))
  intro j
  exact Fin.cases hx.simple (fun k => Fin.cases hd.simple (fun t => Fin.elim0 t) k) j

theorem qualifies_bounded (h : IsSuccLimit β) {I x G i a X D : Γ → Obj β} (ht : Term v I)
    (hu : Term v x) (hg : Term v G) (hi : Term v i) (ha : Term v a)
    (hx : Term v X) (hd : Term v D) :
    Bounded Mem v (fun w => Qualifies (I w) (x w) (G w) (i w) (a w) (X w) (D w)) :=
  (Bounded.mem hi ht).conj ((Bounded.mem ha hu).conj
    ((hx.simple.ball (.mem .last hu.lift)).conj
      ((club_bounded h hu hd).conj (miss_bounded h hg hi ha hx hd))))

theorem image_mem (h : IsSuccLimit β) (hd : Hull H) (x y : H) :
    Mem (hd.imageObj h x) (hd.imageObj h y) ↔ Mem x.val y.val := hd.collapse_mem_iff

theorem image_subset (h : IsSuccLimit β) (hd : Hull H) (x y : H) :
    (∀ u, Mem u x.val → Mem u y.val) ↔
      ∀ u, Mem u (hd.imageObj h x) → Mem u (hd.imageObj h y) := by
  have e := TestCode.collapse_iff h hd
    (allIn (.var 0) (belongs (.var 0) (.var 2)) : RudExpr 2) ![x, y]
  simp only [pass_all, pass_belongs, eval_var] at e
  exact e

theorem image_club (h : IsSuccLimit β) (hd : Hull H) (x D : H) :
    ClubIn x.val D.val ↔ ClubIn (hd.imageObj h x) (hd.imageObj h D) := by
  have t := TestCode.collapse_iff h hd clubCode ![x, D]
  rw [pass_club, pass_club] at t
  exact t

theorem image_qualifies (h : IsSuccLimit β) (hd : Hull H) (I x G i a X D : H) :
    Qualifies I.val x.val G.val i.val a.val X.val D.val ↔
      Qualifies (hd.imageObj h I) (hd.imageObj h x) (hd.imageObj h G) (hd.imageObj h i)
        (hd.imageObj h a) (hd.imageObj h X) (hd.imageObj h D) := by
  have t := TestCode.collapse_iff h hd missCode ![G, i, a, X, D]
  rw [pass_miss, pass_miss] at t
  unfold Qualifies
  exact and_congr (image_mem h hd i I).symm (and_congr (image_mem h hd a x).symm
    (and_congr (image_subset h hd X x) (and_congr (image_club h hd x D) t)))

theorem qualifies_cut (I x G i a X D : Obj β) :
    Qualifies I x (Decision.cut x G) i a X D ↔ Qualifies I x G i a X D := by
  unfold Qualifies
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro c
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  rw [Decision.cut_row, and_iff_right (c.1 u hu)]

end
end OrdinalRecursion.Marked
