module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanEvents
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.FriedmanPressing

namespace OrdinalRecursion.Splitting.Friedman

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β ρ : Ordinal.{u}} {X Y : Obj height.{u} → Prop}
  {Q : Obj height.{u} → Obj height → Prop} {F : ObjRel4 height.{u}}

def Frequent (h : IsSuccLimit β) (b : alpha < β) (ρ : Ordinal.{u})
    (R : Obj β → Obj β → Prop) : Prop :=
  ∀ t < omegaOne, ∃ j, ∃ e : j < omegaOne, t ≤ j ∧
    ∃ k, Cut ρ k ∧ R (point h (e.trans (one_lt_alpha.trans b))) k

theorem frequent_or {h : IsSuccLimit β} {b : alpha < β} {R S : Obj β → Obj β → Prop}
    (p : Frequent h b ρ (fun j k => R j k ∨ S j k)) :
    Frequent h b ρ R ∨ Frequent h b ρ S := by
  by_cases yes : Frequent h b ρ R
  · exact .inl yes
  right
  unfold Frequent at yes
  obtain ⟨a, d⟩ := Classical.not_forall.mp yes
  have l := Classical.byContradiction fun na : ¬ a < omegaOne => d (fun t => (na t).elim)
  intro t ht
  obtain ⟨j, hj, le, k, ck, r⟩ := p (max a t) (max_lt l ht)
  exact ⟨j, hj, (max_le_iff.mp le).2, k, ck,
    r.resolve_left fun q => d (fun _ => ⟨j, hj, (max_le_iff.mp le).1, k, ck, q⟩)⟩

structure Marks (P : Obj height.{u} → Obj height → Prop) (M : Obj height.{u}) : Prop where
  sound : ∀ j k, RowAt M j k → EntryAt P j k
  cover : ∀ x, Cut alpha x → ∃ j k D, RowAt M j k ∧ Graph omegaOne alephL j D ∧ Mem x D

theorem Marks.read {M : Obj height.{u}} (p : Marks Q M) {j k D}
    (r : RowAt M j k) (g : Graph omegaOne alephL j D) : Q D k := by
  obtain ⟨W, w, q⟩ := p.sound j k r
  exact (Graph.right_unique w g) ▸ q

theorem marks (h : IsSuccLimit β) (b : height < β) (l : ρ < alpha)
    {R : Obj β → Obj β → Prop}
    (n : ∀ {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {j k : Γ → Obj β},
      Term v j → Term v k → Bounded Mem v (fun w => R (j w) (k w)))
    (e : ∀ j k, R (up b j) (up b k) ↔ EntryAt Q j k)
    (p : Frequent h (proper.trans b) ρ R) :
    ∃ M, Marks Q M := by
  obtain ⟨T, mt, r⟩ := record h (proper.trans b) l R n
  let M : Obj height := ⟨T.val, S_mono proper.le mt⟩
  refine ⟨M, fun j k m => (e j k).mp ((r (up b j) (up b k)).mp m).2.2, ?_⟩
  intro x cx
  obtain ⟨i, hi, rfl⟩ := (cut_iff limit proper.le _).mp cx
  obtain ⟨t, ht, a⟩ := cofinal hi
  obtain ⟨j, hj, le, k, ck, v⟩ := p t ht
  obtain ⟨u, hu, rfl⟩ := (cut_iff h ((l.trans proper).trans b).le _).mp ck
  exact ⟨point limit (hj.trans (one_lt_alpha.trans proper)),
    point limit (hu.trans (l.trans proper)), segment hj,
    (r _ _).mpr ⟨(cut_point h _).mpr hj, (cut_point h _).mpr hu, v⟩,
    ⟨j, hj, rfl, rfl⟩, (point_mem limit _ _).mpr (a.trans_le (alephL_mono.monotone le))⟩

theorem marked_alternative (n : Native1 Mem X) (m : Native1 Mem Y)
    (q : Native2 Mem Q) (f : Native4 Mem F)
    (all : ∀ i, ∀ hi : i < omegaOne, ∃ a k, Cut ω a ∧ Cut (alephL i) k ∧
      (Low X Q a (segment hi) k ∨ High X Y F (segment hi) k)) :
    (∃ a, Cut ω a ∧ ∃ M, Marks (Low X Q a) M) ∨ ∃ M, Marks (High X Y F) M := by
  have h := isSuccLimit_add height.{u} isSuccLimit_omega0
  have b : height.{u} < height + ω := lt_add_of_pos_right _ omega0_pos
  have z := proper.trans b
  let A := fun a => EntryAt (AboveLow h b X Q a)
  let B := EntryAt (AboveHigh h b X Y F)
  have u {Γ : Type (u + 1)} {v : Scope Γ (Obj (height.{u} + ω))}
      {a j k : Γ → Obj (height.{u} + ω)} (ha : Term v a) (hj : Term v j) (hk : Term v k) :
      Bounded Mem v (fun w => A (a w) (j w) (k w)) :=
    bounded_entryAt h z (R := fun w => AboveLow h b X Q (a w)) hj hk
      (bounded_low h b n q ha.lift .last hk.lift)
  have v {Γ : Type (u + 1)} {s : Scope Γ (Obj (height.{u} + ω))}
      {j k : Γ → Obj (height.{u} + ω)} (hj : Term s j) (hk : Term s k) :
      Bounded Mem s (fun w => B (j w) (k w)) :=
    bounded_entryAt h z (R := fun _ => AboveHigh h b X Y F) hj hk (bounded_high h b n m f .last hk.lift)
  have g (i) (hi : i < omegaOne) : ∃ a k, Cut ω a ∧ Cut (alephL i) k ∧
      (A a (point h (hi.trans (one_lt_alpha.trans z))) k ∨
        B (point h (hi.trans (one_lt_alpha.trans z))) k) := by
    obtain ⟨a, k, ca, ck, w⟩ := all i hi
    refine ⟨up b a, up b k, ca, ck, w.imp (fun r => ?_) (fun r => ?_)⟩
    · exact ⟨up b (segment hi), ⟨i, hi, rfl, rfl⟩, (above_low h b _ _ _).mpr r⟩
    · exact ⟨up b (segment hi), ⟨i, hi, rfl, rfl⟩, (above_high h b _ _).mpr r⟩
  obtain ⟨a, ca, ρ, l, t⟩ := pressing h z (R := fun a j k => A a j k ∨ B j k)
    (fun ha hj hk => (u ha hj hk).disj (v hj hk)) g
  have w := omega_lt_alpha.trans proper
  obtain ⟨d, hd, rfl⟩ := (cut_iff h (w.trans b).le _).mp ca
  let i := point limit (hd.trans w)
  rcases frequent_or (h := h) (b := z) (ρ := ρ) (R := A (up b i)) (S := B) t with r | r
  · exact .inl ⟨i, (cut_point limit _).mpr hd, marks h b l
      (fun hj hk => u (.param (up b i)) hj hk)
      (above_entry b (above_low h b i)) r⟩
  · exact .inr (marks h b l v (above_entry b (above_high h b)) r)

end
end OrdinalRecursion.Splitting.Friedman
