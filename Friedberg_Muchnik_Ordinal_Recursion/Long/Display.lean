module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Cuts
public import Friedberg_Muchnik_Ordinal_Recursion.Long.Rectangle
public import Friedberg_Muchnik_Ordinal_Recursion.Schedule.Enrollment

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal ZFSet Schedule

universe u

variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}

noncomputable abbrev Block (β : Ordinal.{u}) := Set.Iio (theta β)

noncomputable def blockObj (h : IsSuccLimit β) (a : Block β) : Obj β :=
  point h (a.property.trans_le (theta_spec h (names h)).1)

theorem blockObj_mem (h : IsSuccLimit β) (a b : Block β) :
    Mem (blockObj h a) (blockObj h b) ↔ a < b := point_mem h _ _

theorem blockObj_eq (h : IsSuccLimit β) (a b : Block β) :
    blockObj h a = blockObj h b ↔ a = b := (point_eq h _ _).trans Subtype.val_inj

theorem blockObj_cut (h : IsSuccLimit β) (a : Block β) : Cut (theta β) (blockObj h a) :=
  (cut_point h _).mpr a.property

theorem of_block_cut (h : IsSuccLimit β) {x : Obj β} (cx : Cut (theta β) x) :
    ∃ a : Block β, x = blockObj h a := by
  obtain ⟨a, ha, r⟩ := (cut_iff h (theta_spec h (names h)).1 _).mp cx
  exact ⟨⟨a, ha⟩, r⟩

structure Displays (h : IsSuccLimit β) where
  u : Ordinal.{u} → Ordinal.{u}
  f : Ordinal.{u} → Ordinal.{u}
  bounds : Bounds β u f
  entry : Obj β → Obj β → Prop
  bad : Obj β → Obj β → Prop
  read : Obj β → Obj β → Prop
  listing : ListsLevel (theta β) entry
  strict : StrictGraph Mem entry
  cert : ValueCertificate entry bad read
  single : ∀ k x y, read k x → read k y → x = y
  table : StrictCofinalityIndex β → Obj β
  rows : ∀ n : StrictCofinalityIndex β, Table false bad
    (point h ((bounds.graph.maps _ n.property).trans_le (projectum_le h)))
    (point h ((bounds.cert.graph.maps _ n.property).trans_le (projectum_le h))) (table n)

theorem displays (h : IsSuccLimit β) (l : CofBelow β) (s : kappa β < theta β) :
    Nonempty (Displays h) := by
  obtain ⟨u, f, t⟩ := bounds h l s
  obtain ⟨_, E, n, m⟩ := theta_spec h (names h)
  obtain ⟨B, D, c⟩ := n.value_certificate h l
  obtain ⟨R, r, sub, sing, dom⟩ := c.read.uniformize h
  have q (j : StrictCofinalityIndex β) := table_total h l false c.bad
    ((cut_point h ((t.graph.maps _ j.property).trans_le (projectum_le h))).mpr
      (t.graph.maps _ j.property))
    ((cut_point h ((t.cert.graph.maps _ j.property).trans_le (projectum_le h))).mpr
      (t.cert.graph.maps _ j.property))
  exact ⟨⟨u, f, t, E, B, R, m, n, ⟨c.bad, r, c.domain, c.exists_unique,
    fun x k a => dom k (c.decodes x k a), fun x k y a p => c.sound x k y a (sub _ _ p)⟩,
    sing, fun j => (q j).choose, fun j => (q j).choose_spec.1⟩⟩

namespace Displays

variable (d : Displays h)

noncomputable def cut (n : StrictCofinalityIndex β) : Obj β :=
  point h ((d.bounds.graph.maps _ n.property).trans_le (projectum_le h))

noncomputable def certCut (n : StrictCofinalityIndex β) : Obj β :=
  point h ((d.bounds.cert.graph.maps _ n.property).trans_le (projectum_le h))

def At (n U T : Obj β) : Prop :=
  ∃ R, Graph (kappa β) d.u n U ∧ Graph (kappa β) d.f n R ∧ Table false d.bad U R T

theorem at_strict (l : CofBelow β)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {n U T : Γ → Obj β}
    (hn : Term v n) (hu : Term v U) (ht : Term v T) :
    SigmaTwo Mem v (fun w => d.At (n w) (U w) (T w)) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have r := table_strict h l false d.cert.bad hu.lift Term.last ht.lift
  refine ((d.bounds.graph.strict.apply hn.lift hu.lift).conj
    ((d.bounds.cert.graph.strict.apply hn.lift .last).conj r)).ex.congr ?_
  intro w
  apply exists_congr
  intro R
  apply and_congr_right
  intro e
  apply and_congr_right
  intro g
  obtain ⟨i, t, _, a⟩ := e
  obtain ⟨j, b, _, c⟩ := g
  have m : Cut (projectum β) (U w) := mem_toZFSet_iff.mpr ⟨_, d.bounds.graph.maps i t, a⟩
  have q : Cut (projectum β) R := mem_toZFSet_iff.mpr ⟨_, d.bounds.cert.graph.maps j b, c⟩
  exact (and_iff_right m).trans (and_iff_right q)

theorem at_iff (n : StrictCofinalityIndex β) (U T : Obj β) :
    d.At (obj h n) U T ↔ U = d.cut n ∧ T = d.table n := by
  constructor
  · rintro ⟨R, u, f, t⟩
    have eu : U = d.cut n := u.right_unique ⟨_, n.property, rfl, rfl⟩
    have ef : R = d.certCut n := f.right_unique ⟨_, n.property, rfl, rfl⟩
    subst U R
    exact ⟨rfl, obj_ext (fun z => (t z).trans (d.rows n z).symm)⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨d.certCut n, ⟨_, n.property, rfl, rfl⟩, ⟨_, n.property, rfl, rfl⟩, d.rows n⟩

theorem row (n : StrictCofinalityIndex β) (a k : Obj β) :
    RowAt (d.table n) a k ↔ Mem a (d.cut n) ∧ Mem k (d.certCut n) ∧ ¬d.bad a k := by
  rw [RowAt, d.rows]
  constructor
  · rintro ⟨x, y, t, m, b, p⟩
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp t
    exact ⟨m, b, p⟩
  · exact fun t => ⟨a, k, rfl, t⟩

theorem named (n : StrictCofinalityIndex β) (a k : Obj β) (p : RowAt (d.table n) a k) :
    ∃ x, d.read k x ∧ d.entry a x := by
  have t := ((d.row _ _ _).mp p).2.2
  obtain ⟨x, r⟩ := d.cert.decodes _ _ t
  exact ⟨x, r, d.cert.sound _ _ _ t r⟩

theorem stable (n m : StrictCofinalityIndex β) (a k j : Obj β)
    (p : RowAt (d.table n) a k) (q : RowAt (d.table m) a j) : k = j :=
  Display.shown_unique d.cert a (d.certCut n) (d.certCut m) k j
    ((d.row _ _ _).mp p).2 ((d.row _ _ _).mp q).2

theorem mono {n m : StrictCofinalityIndex β} (le : n ≤ m) (a k : Obj β)
    (p : RowAt (d.table n) a k) : RowAt (d.table m) a k := by
  obtain ⟨u, v, t⟩ := (d.row _ _ _).mp p
  exact (d.row _ _ _).mpr
    ⟨toZFSet_subset_toZFSet_iff.mpr (d.bounds.mono n.property m.property le) u,
      toZFSet_subset_toZFSet_iff.mpr (d.bounds.cert.mono n.property m.property le) v, t⟩

def Shown (n : StrictCofinalityIndex β) (a : Block β) (x : Obj β) : Prop :=
  ∃ k, RowAt (d.table n) (blockObj h a) k ∧ d.read k x

theorem show_sound (n : StrictCofinalityIndex β) (a : Block β) (x : Obj β)
    (p : d.Shown n a x) : d.entry (blockObj h a) x := by
  obtain ⟨k, r, m⟩ := p
  exact d.cert.sound _ _ _ ((d.row _ _ _).mp r).2.2 m

theorem eventually_cut {i : Ordinal.{u}} (hi : i < theta β) :
    ∃ n : StrictCofinalityIndex β, ∀ m : StrictCofinalityIndex β, n ≤ m → i < d.u m.val := by
  obtain ⟨n, t, b⟩ := d.bounds.cofinal _ hi
  exact ⟨⟨n, t⟩, fun m r => b.trans_le (d.bounds.mono t m.property r)⟩

theorem permanent {a : Block β} {x : Obj β} (e : d.entry (blockObj h a) x) :
    ∃ n : StrictCofinalityIndex β, ∀ m : StrictCofinalityIndex β, n ≤ m → d.Shown m a x := by
  obtain ⟨n, t⟩ := d.eventually_cut a.property
  obtain ⟨i, hi, k, m, q⟩ := Display.eventually h d.cert d.bounds.cert.graph d.bounds.cert.cof e
  obtain ⟨y, r⟩ := d.cert.decodes _ _ q
  have eq := d.listing.single _ _ _ (d.cert.sound _ _ _ q r) e
  subst y
  refine ⟨max n ⟨i, hi⟩, fun j le => ⟨k, (d.row _ _ _).mpr ⟨?_, ?_, q⟩, r⟩⟩
  · exact toZFSet_mem_toZFSet_iff.mpr (t j ((le_max_left _ _).trans le))
  · exact toZFSet_subset_toZFSet_iff.mpr
      (d.bounds.cert.mono hi j.property ((le_max_right _ _).trans le)) m

theorem onto (x : Obj β) : ∃ a : Block β, d.entry (blockObj h a) x := by
  obtain ⟨a, e⟩ := d.listing.onto x
  obtain ⟨b, rfl⟩ := of_block_cut h (d.listing.domain _ _ e)
  exact ⟨b, e⟩

theorem displays_all (x : Obj β) : ∃ (a : Block β) (n : StrictCofinalityIndex β),
    ∀ m : StrictCofinalityIndex β, n ≤ m → d.Shown m a x := by
  obtain ⟨a, e⟩ := d.onto x
  exact ⟨a, d.permanent e⟩

end Displays
end
end OrdinalRecursion.Long
