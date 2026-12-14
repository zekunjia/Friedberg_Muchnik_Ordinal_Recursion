module

public import Friedberg_Muchnik_Ordinal_Recursion.Long.Run.FinalData

namespace OrdinalRecursion.Long

@[expose] public section

open Order Ordinal Schedule

universe u

variable {β ρ : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β}
  {t : Labels h l ρ} {d : Displays h} {R : Run t d} {A : Bool → Obj β → Prop}
  {x y q : Block β} {a b : Set.Iio ρ} {n m r s : StrictCofinalityIndex β}
  {c : Offer β ρ} {e : Event β ρ}

namespace Run

variable {w : Obj β} {i : Bool}

theorem row_in_block (u : R.data.row y b r w) : R.data.blockSet y w :=
  (mem_block h l).mpr ⟨_, (cut_point h _).mpr (b.property.trans_le t.le),
    _, obj_cut h r, (mem_row h l).mp u⟩

theorem separate_blocks (u : R.data.blockSet y w) (v : R.data.blockSet x w) : y = x :=
  (blockObj_eq h _ _).mp (((mem_block h l).mp u).unique l ((mem_block h l).mp v))

theorem separate_rows (u : R.data.row y b r w) (v : R.data.row y a s w) : b = a ∧ r = s := by
  obtain ⟨_, p, q⟩ := ((mem_row h l).mp u).unique l ((mem_row h l).mp v)
  exact ⟨(t.labelObj_eq _ _).mp p, (obj_eq h _ _).mp q⟩

theorem input_row (k : R.Dynamics) (v : Mem w (R.input y b r)) : R.data.row y b r w := by
  unfold input branch at v
  split at v
  · exact v
  · exact (mem_row h l).mpr ⟨_, k.column r, (mem_column h l).mp v⟩

theorem input_full (k : R.Dynamics) (y : Block β) (b : Set.Iio ρ) (r : StrictCofinalityIndex β) :
    FullSupport (projectum β) (R.input y b r) := by
  have sub := Single.below_domain h l le_rfl (W := R.input y b r)
    (fun _ m => ((mem_row h l).mp (input_row k m)).domain)
  obtain ⟨j, hj, v⟩ := column_coord h l ((cut_point h _).mpr
      (y.property.trans_le (theta_le h (names h)))) (t.label_small b) (Labels.tick_small h r)
    (k.column r)
  have incl (x : Obj β) (g : Addresses.Row h (projectum β) x (point h (hj.trans (l.proper h)))) :
      Mem x (R.input y b r) := by
    have m : Column h (blockObj h y) (t.labelObj b) (obj h r) (R.column r) x := v x g
    unfold input branch
    split
    · exact (mem_row h l).mpr ⟨_, k.column r, m⟩
    · exact (mem_column h l).mpr m
  have a := (sigmaOneCof_limit h).pos
  let f := fun i : Set.Iio (projectum β) =>
    (⟨Addresses.address 0 j i.val, Addresses.address_lt h l a hj i.property⟩ :
      Set.Iio (projectum β))
  have mono : StrictMono f := fun _ _ e => Addresses.address_strict 0 j e
  have all (i : Set.Iio (projectum β)) : (f i).val.toZFSet ∈ (R.input y b r).val :=
    incl (point h ((f i).property.trans (l.proper h))) ((Addresses.row_iff h l le_rfl).mpr
      ⟨j, hj, rfl, 0, a, i.val, i.property, rfl⟩)
  apply (OrderType.fullSupport_iff h l sub).mpr
  refine (OrderType.length_le h l _).eq_of_not_lt ?_
  intro lt
  let u : Set.Iio (projectum β) := ⟨OrderType.length (R.input y b r), lt⟩
  let z := point h ((f u).property.trans_le (projectum_le h))
  obtain ⟨w, rw, _⟩ := OrderType.index_total h l sub (show Mem z (R.input y b r) from all u)
  have ge := OrderType.rank_lower h l sub mono all u rw
  have small : w.val ∈ u.val.toZFSet := (OrderType.index_range h l).1 ⟨z, rw⟩
  exact ZFSet.mem_irrefl _ (ge small)

theorem tail_iff (R : Run t d) (v : ¬t.AboveKappa) :
    Mem w (tail h l (blockObj h y) (obj h n)) ↔ R.data.Tail y n w := by
  have eq : ρ = kappa β := le_antisymm (le_of_not_gt v) t.kappa
  rw [mem_tail]
  constructor
  · rintro ⟨a, c, m, q, u, z⟩
    obtain ⟨b, rfl⟩ := t.of_label_cut (eq.symm ▸ c)
    obtain ⟨r, rfl⟩ := of_cut h q
    exact ⟨b, r, (obj_mem h _ _).mp u, (mem_row h l).mpr z⟩
  · rintro ⟨b, r, lt, z⟩
    exact ⟨_, (cut_point h _).mpr (b.property.trans_eq eq), _, obj_cut h r,
      (obj_mem h _ _).mpr lt, (mem_row h l).mp z⟩

theorem copies_iff (R : Run t d) (v : t.Valid y b) (p : t.Valid y a) (j : t.source y a = i) :
    t.Copies (blockObj h y) (t.labelObj b) (t.labelObj a) (obj h n) (boolObj h i) ↔
      R.data.Copies y b n a := by
  subst i
  rw [Labels.Copies, t.sourceAt_eq v, t.reportAt_eq v, t.reportAt_eq p]
  constructor
  · intro f s z sn zb m
    exact f (obj h s) (obj_cut h s) (sn.lt_or_eq.imp (obj_mem h _ _).mpr (obj_eq h _ _).mpr)
      _ ((t.labelObj_mem _ _).mpr zb) m
  · intro f m cm g z hz e
    obtain ⟨s, rfl⟩ := of_cut h cm
    obtain ⟨c, cv, rfl⟩ := (cut_iff h (b.property.trans t.card.1).le _).mp hz
    exact f s ⟨c, cv.trans b.property⟩ (g.elim (fun p => ((obj_mem h _ _).mp p).le)
      (fun p => ((obj_eq h _ _).mp p).le)) cv e

theorem hit_iff (R : Run t d) (v : t.Valid y b) :
    Mem w (t.hit (blockObj h y) (t.labelObj b) (obj h n) (boolObj h i)) ↔
      R.data.Hit y b n i w := by
  rw [t.mem_hit]
  constructor
  · rintro ⟨z, c, j, m, g, q, r⟩
    obtain ⟨a, rfl⟩ := t.of_label_cut c
    obtain ⟨p, z⟩ := t.validSide_iff.mp j
    obtain rfl := (Short.bit_eq h _ _).mp z
    rw [t.reportAt_eq p] at g
    exact ⟨a, p, (t.labelObj_mem _ _).mp m, rfl, g,
      (R.copies_iff v p rfl).mp q, (mem_row h l).mpr r⟩
  · rintro ⟨a, p, ba, eq, g, q, r⟩
    change t.Valid y a at p
    change t.source y a = i at eq
    subst i
    refine ⟨_, t.labelObj_cut a, t.validSide_iff.mpr ⟨p, rfl⟩, (t.labelObj_mem _ _).mpr ba, ?_,
      (R.copies_iff v p rfl).mpr q, (mem_row h l).mp r⟩
    rw [t.reportAt_eq p]
    exact g

end Run
end
end OrdinalRecursion.Long
