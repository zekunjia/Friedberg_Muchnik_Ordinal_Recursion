module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Labels.Parameters

namespace OrdinalRecursion.Long.Labels

@[expose] public section

open Ordinal Order ZFSet Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β} (t : Labels h l ρ)

structure Fields (β : Ordinal.{u}) where
  source : Bool
  arg : Block β
  inner : Obj β
  outer : Obj β

def ReadsFields (y : Block β) (b : Set.Iio ρ) (v : Fields β) : Prop :=
  t.Spec (blockObj h y) (t.labelObj b) (boolObj h v.source)
    (blockObj h v.arg) v.inner v.outer

def Valid (y : Block β) (b : Set.Iio ρ) : Prop := ∃ v, t.ReadsFields y b v

noncomputable def data (y : Block β) (b : Set.Iio ρ) : Fields β := by
  classical
  exact if p : t.Valid y b then p.choose else
    ⟨false, ⟨0, (theta_limit h l).pos⟩, zeroObj h, zeroObj h⟩

noncomputable def source (y : Block β) (b : Set.Iio ρ) : Bool := (t.data y b).source

noncomputable def arg (y : Block β) (b : Set.Iio ρ) : Block β := (t.data y b).arg

noncomputable def inner (y : Block β) (b : Set.Iio ρ) : Obj β := (t.data y b).inner

noncomputable def outer (y : Block β) (b : Set.Iio ρ) : Obj β := (t.data y b).outer

noncomputable def code (d : Displays h) (y : Block β) (b : Set.Iio ρ) : Obj β := by
  classical
  exact if p : ∃ x, d.entry (blockObj h (t.arg y b)) x then p.choose else zeroObj h

def Ready (d : Displays h) (y : Block β) (b : Set.Iio ρ) (n : StrictCofinalityIndex β) : Prop :=
  b.val < d.u n.val ∧ d.Shown n (t.arg y b) (t.code d y b)

variable {y : Block β} {b : Set.Iio ρ} {d : Displays h}
  {n : StrictCofinalityIndex β} {i a U V x : Obj β}

theorem spec (p : t.Valid y b) :
    t.Spec (blockObj h y) (t.labelObj b) (boolObj h (t.source y b))
      (blockObj h (t.arg y b)) (t.inner y b) (t.outer y b) := by
  change t.ReadsFields y b (t.data y b)
  simp only [data, p, ↓reduceDIte]
  exact p.choose_spec

theorem spec_iff : t.Spec (blockObj h y) (t.labelObj b) i a U V ↔
    t.Valid y b ∧ i = boolObj h (t.source y b) ∧ a = blockObj h (t.arg y b) ∧
      U = t.inner y b ∧ V = t.outer y b := by
  constructor
  · intro p
    obtain ⟨c, rfl⟩ := of_block_cut h p.2.2.2.1
    have e : ∃ j, i = boolObj h j :=
      p.2.2.1.elim (fun q => ⟨false, q⟩) (fun q => ⟨true, q⟩)
    obtain ⟨j, rfl⟩ := e
    have v : t.Valid y b := ⟨⟨j, c, U, V⟩, p⟩
    exact ⟨v, t.single p (t.spec v)⟩
  · rintro ⟨v, rfl, rfl, rfl, rfl⟩
    exact t.spec v

theorem block_ok (p : t.Valid y b) : t.BlockOK y := by
  obtain ⟨_, _, _, _, _, _, _, a⟩ := t.spec p
  rcases a with ⟨e, u, _⟩ | ⟨_, r, _⟩
  · exact .inl ⟨e, (point_eq h _ h.pos).mp u⟩
  · exact .inr ((point_mem h _ _).mp r)

theorem reports_small (y : Block β) (b : Set.Iio ρ) :
    (t.inner y b).val ∈ S (projectum β) ∧ (t.outer y b).val ∈ S (projectum β) := by
  have z : (zeroObj h).val ∈ S (projectum β) :=
    (toZFSet_mem_S (projectum_limit h)).mpr (projectum_limit h).pos
  by_cases p : t.Valid y b
  · obtain ⟨_, hb, _, _, _, _, o, a⟩ := t.spec p
    constructor
    · rcases o with ⟨_, g⟩ | ⟨_, e, _⟩
      · have r := ((t.pred.row (toZFSet_subset_toZFSet_iff.mpr t.bound hb)).mp g).1
        exact (Marked.pair_fields (S_transitive _) (Marked.pair_fields (S_transitive _) r).2).2
      · rw [e]
        exact z
    · rcases a with ⟨_, _, e, _⟩ | ⟨lt, _, _, _, _, _, _, _, q⟩
      · rw [e]
        exact z
      · rcases t.mode with e | ⟨_, _, g, _⟩
        · exact (lt.ne e.1).elim
        exact l.subset_carrier h (uniformization h)
          (y.property.trans_le (theta_le h (names h))) (t.outer y b).property
          (g.list_domain _ _ _ q).2.2
  · simp only [inner, outer, data, p, ↓reduceDIte]
    exact ⟨z, z⟩

theorem code_eq (e : d.entry (blockObj h (t.arg y b)) x) : t.code d y b = x := by
  have p : ∃ z, d.entry (blockObj h (t.arg y b)) z := ⟨x, e⟩
  simp only [code, p, ↓reduceDIte]
  exact d.listing.single _ _ _ p.choose_spec e

theorem shown_code (e : d.Shown n (t.arg y b) x) : t.code d y b = x :=
  t.code_eq (d.show_sound _ _ _ e)

theorem ready_iff :
    t.Ready d y b n ↔ Mem (t.labelObj b) (d.cut n) ∧
      ∃ k, RowAt (d.table n) (blockObj h (t.arg y b)) k := by
  constructor
  · rintro ⟨m, k, e, _⟩
    exact ⟨toZFSet_mem_toZFSet_iff.mpr m, k, e⟩
  · rintro ⟨m, k, e⟩
    obtain ⟨x, r, u⟩ := d.named _ _ _ e
    exact ⟨toZFSet_mem_toZFSet_iff.mp m, k, e, (t.code_eq u).symm ▸ r⟩

theorem permanent (e : d.entry (blockObj h (t.arg y b)) x) :
    ∃ n : StrictCofinalityIndex β, ∀ m, n ≤ m → t.Ready d y b m := by
  obtain ⟨n, p⟩ := d.eventually_cut (b.property.trans_le t.le)
  obtain ⟨s, q⟩ := d.permanent e
  refine ⟨max n s, fun m hm => ⟨p _ ((le_max_left _ _).trans hm), ?_⟩⟩
  rw [t.code_eq e]
  exact q _ ((le_max_right _ _).trans hm)

end
end OrdinalRecursion.Long.Labels
