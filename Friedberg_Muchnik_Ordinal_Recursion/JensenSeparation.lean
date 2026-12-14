module

public import Friedberg_Muchnik_Ordinal_Recursion.Levels
import Mathlib.Data.Fintype.EquivFin

namespace OrdinalRecursion

@[expose] public section

universe u

open ZFSet

variable {β : Ordinal.{u}} {Γ : Type (u + 1)} {v : Scope Γ (Obj β)}
  {x y : Γ → Obj β} {f g : Γ → ZFSet.{u}} {p q : Γ → Prop}

def HasRudCode (v : Scope Γ (Obj β)) (f : Γ → ZFSet.{u}) : Prop :=
  ∃ s : Set (Γ → Obj β), s.Finite ∧ (∀ t ∈ s, Term v t) ∧
    ∀ {n : ℕ} (σ : (Γ → Obj β) → RudExpr n), ∃ e : RudExpr n,
      ∀ (w : Γ) (a : Fin n → ZFSet.{u}),
        (∀ t ∈ s, (σ t).eval a = (t w).val) → e.eval a = f w

theorem Term.hasRudCode (h : Term v x) : HasRudCode v (fun w => (x w).val) := by
  refine ⟨{x}, Set.finite_singleton _, ?_, fun σ => ⟨σ x, fun _ _ ht => ht x (by simp)⟩⟩
  rintro t (rfl : t = x)
  exact h

namespace HasRudCode

theorem internal (hf : HasRudCode v f) (d : Obj β) (w : Γ) : f w ∈ S β := by
  classical
  obtain ⟨s, hs, _, h⟩ := hf
  let _ := hs.fintype
  let m := Fintype.card s
  let e : s ≃ Fin m := Fintype.equivFin s
  let σ : (Γ → Obj β) → RudExpr (m + 1) := fun t =>
    if ht : t ∈ s then .var (e ⟨t, ht⟩).succ else .var 0
  let a : Fin (m + 1) → Obj β := Fin.cons d fun i => (e.symm i).val w
  obtain ⟨b, hb⟩ := h σ
  have he : b.eval (fun i => (a i).val) = f w := by
    apply hb
    intro t ht
    simp [σ, ht, RudExpr.eval, a]
  rw [← he]
  exact S_rudClosed β b _ (fun i => (a i).property)

theorem congr (hf : HasRudCode v f) (h : ∀ w, f w = g w) : HasRudCode v g :=
  (funext h : f = g) ▸ hf

private theorem binary (hf : HasRudCode v f) (hg : HasRudCode v g)
    (op : ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (b : ∀ {n : ℕ}, RudExpr n → RudExpr n → RudExpr n)
    (hb : ∀ {n : ℕ} (r s : RudExpr n) (a : Fin n → ZFSet.{u}),
      (b r s).eval a = op (r.eval a) (s.eval a)) :
    HasRudCode v (fun w => op (f w) (g w)) := by
  obtain ⟨s, hs, hts, hs'⟩ := hf
  obtain ⟨t, ht, htt, ht'⟩ := hg
  refine ⟨s ∪ t, hs.union ht, fun u hu => hu.elim (hts u) (htt u), ?_⟩
  intro n σ
  obtain ⟨r, hr⟩ := hs' σ
  obtain ⟨l, hl⟩ := ht' σ
  refine ⟨b r l, fun w a ha => ?_⟩
  rw [hb, hr w a (fun u hu => ha u (.inl hu)), hl w a (fun u hu => ha u (.inr hu))]

theorem diff (hf : HasRudCode v f) (hg : HasRudCode v g) :
    HasRudCode v (fun w => f w \ g w) :=
  hf.binary hg (· \ ·) RudExpr.diff (fun _ _ _ => rfl)

theorem join (hf : HasRudCode v f) (hg : HasRudCode v g) :
    HasRudCode v (fun w => f w ∪ g w) :=
  hf.binary hg (· ∪ ·) RudExpr.join RudExpr.eval_join

theorem singleton (hf : HasRudCode v f) : HasRudCode v (fun w => ({f w} : ZFSet)) :=
  hf.binary hf (fun x _ => {x}) (fun x _ => x.sing) (fun a _ v => a.eval_sing v)

theorem empty (hf : HasRudCode v f) : HasRudCode v (fun _ => ∅) := by
  apply (hf.diff hf).congr
  intro w
  ext z
  simp

end HasRudCode

noncomputable def objectUnion (x : Γ → Obj β) (g : Γ × Obj β → ZFSet.{u}) (w : Γ) :
    ZFSet.{u} :=
  ⋃ z : (x w).val, g (w, objOfMem (y := x w) z.property)

theorem mem_objectUnion {g : Γ × Obj β → ZFSet.{u}} {w : Γ} {z : ZFSet.{u}} :
    z ∈ objectUnion x g w ↔ ∃ y : Obj β, Mem y (x w) ∧ z ∈ g (w, y) := by
  rw [objectUnion, mem_iUnion]
  exact ⟨fun ⟨a, h⟩ => ⟨objOfMem (y := x w) a.property, a.property, h⟩,
    fun ⟨y, hy, h⟩ => ⟨⟨y.val, hy⟩, h⟩⟩

private theorem term_prev {t : Γ × Obj β → Obj β} (ht : Term (Bind v) t)
    (hn : t ≠ Prod.snd) (w : Γ) (a b : Obj β) : t (w, a) = t (w, b) := by
  cases ht with
  | param => rfl
  | var h =>
    cases h with
    | last => exact (hn rfl).elim
    | prev => rfl

theorem HasRudCode.bUnion {g : Γ × Obj β → ZFSet.{u}}
    (hg : HasRudCode (Bind v) g) (hx : Term v x) : HasRudCode v (objectUnion x g) := by
  classical
  obtain ⟨s, hs, hts, hs'⟩ := hg
  let drop : (Γ × Obj β → Obj β) → Γ → Obj β := fun t w => t (w, x w)
  refine ⟨insert x (drop '' s), (hs.image drop).insert _, ?_, ?_⟩
  · rintro t (rfl | ⟨r, hr, rfl⟩)
    · exact hx
    · apply (hts r hr).subst (f := fun w => (w, x w))
      intro z hz
      cases hz with
      | last => exact hx
      | prev h => exact .var h
  intro n σ
  let τ : (Γ × Obj β → Obj β) → RudExpr (n + 1) := fun t =>
    if t = Prod.snd then .var 0 else (σ (drop t)).lift
  obtain ⟨e, he⟩ := hs' τ
  refine ⟨.bUnion (σ x) e, fun w a ha => ?_⟩
  have he' (y : Obj β) : e.eval (Fin.cons y.val a) = g (w, y) := by
    apply he
    intro t ht
    by_cases h : t = Prod.snd
    · subst t
      simp [τ, RudExpr.eval]
    · rw [show τ t = (σ (drop t)).lift by simp [τ, h], RudExpr.eval_lift]
      rw [ha _ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem drop ht))]
      exact congrArg Subtype.val (term_prev (hts _ ht) h w (x w) y)
  ext z
  rw [RudExpr.mem_eval_bUnion, ha _ (Set.mem_insert _ _), mem_objectUnion]
  constructor
  · rintro ⟨y, hy, hz⟩
    let y' := objOfMem (y := x w) hy
    exact ⟨y', hy, (he' y') ▸ hz⟩
  · rintro ⟨y, hy, hz⟩
    exact ⟨y.val, hy, (he' y).symm ▸ hz⟩

def truthFlag (P : Prop) : ZFSet.{u} := ({∅} : ZFSet.{u}).sep (fun _ => P)

@[simp] theorem mem_truthFlag {z : ZFSet.{u}} {P : Prop} :
    z ∈ truthFlag P ↔ z = ∅ ∧ P := by
  rw [truthFlag, mem_sep, mem_singleton]

noncomputable def repeatUnion (a b : ZFSet.{u}) : ZFSet.{u} := ⋃ _ : a, b

theorem mem_repeatUnion {z a b : ZFSet.{u}} :
    z ∈ repeatUnion a b ↔ ∃ y ∈ a, z ∈ b := by
  rw [repeatUnion, mem_iUnion]
  exact ⟨fun ⟨y, h⟩ => ⟨y.val, y.property, h⟩, fun ⟨y, hy, h⟩ => ⟨⟨y, hy⟩, h⟩⟩

namespace HasRudCode

theorem repeatConst (hf : HasRudCode v f) (hg : HasRudCode v g) :
    HasRudCode v (fun w => repeatUnion (f w) (g w)) := by
  refine hf.binary hg repeatUnion (fun a b => .bUnion a b.lift) ?_
  intro n a b r
  ext z
  simp only [RudExpr.mem_eval_bUnion, RudExpr.eval_lift, mem_repeatUnion]

theorem flag_empty (hf : HasRudCode v f) :
    HasRudCode v (fun w => truthFlag (f w = ∅)) := by
  have h := hf.empty.singleton
  apply (h.diff (hf.repeatConst h)).congr
  intro w
  ext z
  rw [mem_sdiff, mem_singleton, mem_repeatUnion, mem_truthFlag]
  refine and_congr_right fun hz => ?_
  simp [hz, eq_empty (f w)]

theorem flag_mem (hf : HasRudCode v f) (hg : HasRudCode v g) :
    HasRudCode v (fun w => truthFlag (f w ∈ g w)) := by
  apply (hf.singleton.diff hg).flag_empty.congr
  intro w
  congr 1
  apply propext
  simp [eq_empty]

theorem flag_eq (hf : HasRudCode v f) (hg : HasRudCode v g) :
    HasRudCode v (fun w => truthFlag (f w = g w)) := by
  apply ((hf.diff hg).join (hg.diff hf)).flag_empty.congr
  intro w
  congr 1
  apply propext
  constructor
  · intro h
    ext z
    have hz := (eq_empty _).mp h z
    simp only [mem_union, mem_sdiff] at hz
    tauto
  · intro h
    rw [h]
    ext
    simp

theorem flag_neg (hp : HasRudCode v (fun w => truthFlag (p w))) :
    HasRudCode v (fun w => truthFlag (¬p w)) := by
  apply (hp.empty.singleton.diff hp).congr
  intro w
  ext z
  simp only [mem_sdiff, mem_singleton, mem_truthFlag]
  tauto

theorem flag_conj (hp : HasRudCode v (fun w => truthFlag (p w)))
    (hq : HasRudCode v (fun w => truthFlag (q w))) :
    HasRudCode v (fun w => truthFlag (p w ∧ q w)) := by
  apply (hp.diff (hp.diff hq)).congr
  intro w
  ext z
  simp only [mem_sdiff, mem_truthFlag]
  tauto

theorem flag_ball {r : Γ × Obj β → Prop}
    (hr : HasRudCode (Bind v) (fun w => truthFlag (r w))) (hx : Term v x) :
    HasRudCode v (fun w => truthFlag (∀ y : Obj β, Mem y (x w) → r (w, y))) := by
  apply (hr.flag_neg.bUnion hx).flag_empty.congr
  intro w
  congr 1
  apply propext
  rw [eq_empty]
  simp only [mem_objectUnion, mem_truthFlag]
  constructor
  · intro h y hy
    by_contra hn
    exact h ∅ ⟨y, hy, rfl, hn⟩
  · rintro h _ ⟨y, hy, _, hn⟩
    exact hn (h y hy)

end HasRudCode

theorem Bounded.truthFlag (hp : Bounded Mem v p) :
    HasRudCode v (fun w => OrdinalRecursion.truthFlag (p w)) := by
  induction hp with
  | eq hx hy =>
    apply (hx.hasRudCode.flag_eq hy.hasRudCode).congr
    intro w
    rw [Subtype.val_inj]
  | mem hx hy => exact hx.hasRudCode.flag_mem hy.hasRudCode
  | neg _ ih => exact ih.flag_neg
  | conj _ _ ih ik => exact ih.flag_conj ik
  | ball hx _ ih => exact ih.flag_ball hx

noncomputable def separated (x : Γ → Obj β) (r : Γ × Obj β → Prop) (w : Γ) : ZFSet.{u} :=
  objectUnion x (fun u => repeatUnion (truthFlag (r u)) {u.2.val}) w

theorem Bounded.separation_code {r : Γ × Obj β → Prop}
    (hr : Bounded Mem (Bind v) r) (hx : Term v x) : HasRudCode v (separated x r) :=
  (hr.truthFlag.repeatConst (Term.last (v := v)).hasRudCode.singleton).bUnion hx

theorem mem_separated {r : Γ × Obj β → Prop} {w : Γ} {y : Obj β} :
    y.val ∈ separated x r w ↔ Mem y (x w) ∧ r (w, y) := by
  simp only [separated, mem_objectUnion, mem_repeatUnion, mem_truthFlag,
    mem_singleton, Subtype.val_inj]
  constructor
  · rintro ⟨z, hz, _, ⟨_, hr⟩, rfl⟩
    exact ⟨hz, hr⟩
  · rintro ⟨hy, hr⟩
    exact ⟨y, hy, ∅, ⟨rfl, hr⟩, rfl⟩

theorem Bounded.separation {r : Γ × Obj β → Prop}
    (hr : Bounded Mem (Bind v) r) (hx : Term v x) (w : Γ) :
    ∃ y : Obj β, ∀ z : Obj β, Mem z y ↔ Mem z (x w) ∧ r (w, z) :=
  ⟨⟨separated x r w, (hr.separation_code hx).internal (x w) w⟩, fun _ => mem_separated⟩

theorem Bounded.separate {p : Obj β → Prop}
    (hp : Bounded Mem (coords 1) (fun w => p (w 0))) (x : Obj β) :
    ∃ y : Obj β, ∀ z : Obj β, Mem z y ↔ Mem z x ∧ p z := by
  have h : Bounded Mem (Bind (coords 1)) (fun w => p w.2) := by
    apply hp.subst (s := Bind (coords 1)) (f := fun w : (Fin 1 → Obj β) × Obj β => fun _ => w.2)
    rintro _ ⟨_, rfl⟩
    exact .last
  exact h.separation (.param x) ![x]

end

end OrdinalRecursion
