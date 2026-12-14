module

public import Friedberg_Muchnik_Ordinal_Recursion.OrderType.Enumeration

@[expose] public section

namespace OrdinalRecursion
open Ordinal Order ZFSet

universe u
variable {β δ : Ordinal.{u}} {X Y Z F G : Obj β}

theorem InjectionTable.compose (a : InjectionTable X Y F) (b : InjectionTable Y Z G) :
    ∃ J, InjectionTable X Z J := by
  let P := fun t => ∃ x, Mem x X ∧ ∃ z, Mem z Z ∧ t = Eval.pair x z ∧
    ∃ y, Mem y Y ∧ RowAt F x y ∧ RowAt G y z
  let B : Obj β := ⟨ZFSet.prod X.val Z.val, (S_rudClosed _).prod X.property Z.property⟩
  have t := @Term.coord (Obj β) 1 0
  have x := Term.last (v := coords (α := Obj β) 1)
  have z := Term.last (v := Bind (coords (α := Obj β) 1))
  have test : Bounded Mem (coords 1) (fun w => P (w 0)) :=
    (Term.param X).simple.bex ((Term.param Z).simple.bex
      ((t.lift.lift.simple.eq (x.lift.simple_pair z)).conj
        ((Term.param Y).simple.bex ((Bounded.rowAt (.param F) x.lift.lift .last).conj
          (.rowAt (.param G) .last z.lift)))))
  obtain ⟨J, hJ⟩ := test.separate (p := P) B
  have read (i j) (ij : RowAt J i j) : ∃ y, Mem y Y ∧ RowAt F i y ∧ RowAt G y j := by
    obtain ⟨_, r, _, s, _, e, p⟩ := (hJ _).mp ij
    obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp e
    exact p
  refine ⟨J, ?_, ?_⟩
  · intro i hi
    obtain ⟨y, hy, r⟩ := a.1 i hi
    obtain ⟨j, hj, s⟩ := b.1 y hy
    refine ⟨j, hj, (hJ _).mpr ⟨?_, i, hi, j, hj, rfl, y, hy, r, s⟩⟩
    exact pair_mem_prod.mpr ⟨hi, hj⟩
  · intro i hi k hk j hj w hw r s
    obtain ⟨y, hy, u, v⟩ := read i j r
    obtain ⟨z, hz, m, n⟩ := read k w s
    exact (a.2 i hi k hk y hy z hz u m).trans (b.2 y hy z hz j hj w hw v n)

namespace OrderType

theorem injection_ranks (h : IsSuccLimit β) (l : CofBelow β) (sub : Below X) :
    ∃ G, InjectionTable X (point h ((length_le h l X).trans_lt (l.proper h))) G := by
  obtain ⟨G, _, g⟩ := inverse_table h l X
  refine ⟨G, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, iz, _⟩ := index_total h l sub hx
    exact ⟨z, (index_range h l).1 ⟨x, iz⟩, (g _ _).2 iz⟩
  · intro x _ y _ u _ v _ s t
    have r := (g _ _).1 s
    have q := (g _ _).1 t
    exact ⟨by rintro rfl; exact r.unique h l q, by rintro rfl; exact r.injective h l q⟩

theorem longEnough_iff_injection (h : IsSuccLimit β) (l : CofBelow β) (sub : Below X)
    (hc : MCardinal β δ) :
    LongEnough X (point h hc.1) ↔ ∃ J, InjectionTable (point h hc.1) X J := by
  refine ⟨inj_into h l hc.1, ?_⟩
  rintro ⟨J, j⟩
  obtain ⟨G, g⟩ := injection_ranks h l sub
  obtain ⟨U, u⟩ := j.compose g
  apply (longEnough_iff h l hc.1).2
  exact le_of_not_gt fun lt => hc.2 _ lt (u.target h _ _)

theorem Index.reflect (h : IsSuccLimit β) (l : CofBelow β)
    {x y a b : Obj β} (r : Index X x a) (s : Index X y b) (lt : Mem a b) : Mem x y := by
  rcases compare h (r.cuts h l).1 (s.cuts h l).1 with v | rfl | v
  · exact v
  · exact (mem_irrefl _ (r.unique h l s ▸ lt : Mem b b)).elim
  · have q := s.strict h l r v
    exact (lt_asymm (rank_lt_of_mem lt) (rank_lt_of_mem q)).elim

/-- The order type of the ordinals in `X` under `<` is `length X`.
The lift accounts for the universe of the subtype of ordinals. -/
theorem length_eq_orderType (h : IsSuccLimit β) (l : CofBelow β)
    (X : Obj β) (sub : Below X) :
    typeLT {ξ : Ordinal.{u} // ξ.toZFSet ∈ X.val} =
      Ordinal.lift.{u + 1} (length X) := by
  let S := {ξ : Ordinal.{u} // ξ.toZFSet ∈ X.val}
  let T := Set.Iio (length X)
  have lt (x : S) : x.val < β :=
    (toZFSet_mem_toZFSet_iff.mp (sub x.property)).trans_le (projectum_le h)
  let pt (x : S) := point h (lt x)
  have bound := (length_le h l X).trans (projectum_le h)
  let idx (i : T) := point h (i.property.trans_le bound)
  have exists_index (x : S) : ∃ i : T, Index X (pt x) (idx i) := by
    obtain ⟨y, xy, _⟩ := index_total h l sub (show Mem (pt x) X from x.property)
    obtain ⟨i, hi, rfl⟩ := (cut_iff h bound y).mp ((index_range h l).mp ⟨_, xy⟩)
    exact ⟨⟨i, hi⟩, xy⟩
  choose f hf using exists_index
  have inj : Function.Injective f := by
    intro x y eq
    have e := (hf x).injective h l (show Index X (pt y) (idx (f x)) from eq.symm ▸ hf y)
    exact Subtype.ext ((point_eq h _ _).mp e)
  have surj : Function.Surjective f := by
    intro i
    obtain ⟨x, r⟩ := (index_range h l).mpr
      (show Cut (length X) (idx i) from toZFSet_mem_toZFSet_iff.mpr i.property)
    obtain ⟨a, ha, rfl⟩ := (cut_iff h (projectum_le h) x).mp (r.cuts h l).1
    let y : S := ⟨a, (r.cuts h l).2.2⟩
    exact ⟨y, Subtype.ext ((point_eq h _ _).mp ((hf y).unique h l r))⟩
  rw [← type_lt_Iio]
  apply Ordinal.type_eq.mpr
  refine ⟨⟨Equiv.ofBijective f ⟨inj, surj⟩, ?_⟩⟩
  intro x y
  change (f x).val < (f y).val ↔ x.val < y.val
  rw [← point_mem h ((f x).property.trans_le bound) ((f y).property.trans_le bound),
    ← point_mem h (lt x) (lt y)]
  exact ⟨(hf x).reflect h l (hf y), (hf x).strict h l (hf y)⟩

theorem rank_lower (h : IsSuccLimit β) (l : CofBelow β) (sub : Below X)
    {f : Set.Iio (projectum β) → Set.Iio (projectum β)} (m : StrictMono f)
    (s : ∀ i, (f i).val.toZFSet ∈ X.val) (i : Set.Iio (projectum β))
    {a : Obj β} (t : Index X (point h ((f i).property.trans_le (projectum_le h))) a) :
    i.val.toZFSet ⊆ a.val := by
  induction i using WellFoundedLT.induction generalizing a with
  | ind i ih =>
    intro z hz
    obtain ⟨j, hj, rfl⟩ := mem_toZFSet_iff.mp hz
    let k : Set.Iio (projectum β) := ⟨j, hj.trans i.property⟩
    let y := point h ((f k).property.trans_le (projectum_le h))
    have yx : Mem y X := s k
    obtain ⟨b, r, _⟩ := index_total h l sub yx
    have lt := r.strict h l t ((point_mem h _ _).mpr (m (show k < i from hj)))
    obtain ⟨γ, _, eq⟩ := mem_toZFSet_iff.1 (t.cuts h l).2.1
    have o : a.val.IsOrdinal := eq ▸ isOrdinal_toZFSet γ
    have ge := ih k hj r
    obtain ⟨ν, _, v⟩ := mem_toZFSet_iff.1 (r.cuts h l).2.1
    have jn : j ≤ ν := toZFSet_subset_toZFSet_iff.1 (by rw [v];exact ge)
    rcases jn.lt_or_eq with yes | rfl
    · exact o.isTransitive.mem_trans (by rw [← v]; exact toZFSet_mem_toZFSet_iff.2 yes) lt
    · exact v.symm ▸ (show b.val ∈ a.val from lt)

theorem fullSupport_iff (h : IsSuccLimit β) (l : CofBelow β) (sub : Below X) :
    FullSupport (projectum β) X ↔ length X = projectum β := by
  constructor
  · rintro ⟨f, m, s⟩
    have all (i) := (s _).2 ⟨i, rfl⟩
    refine (length_le h l X).eq_of_not_lt ?_
    intro lt
    let i : Set.Iio (projectum β) := ⟨length X, lt⟩
    let x := point h ((f i).property.trans_le (projectum_le h))
    obtain ⟨a, t, _⟩ := index_total h l sub (show Mem x X from all i)
    have ge := rank_lower h l sub m all i t
    have la : a.val ∈ i.val.toZFSet := (index_range h l).1 ⟨x, t⟩
    exact mem_irrefl _ (ge la)
  · intro eq
    let pt := fun i : Set.Iio (projectum β) => point h (i.property.trans_le (projectum_le h))
    have index (i : Set.Iio (projectum β)) :
        ∃ j : Set.Iio (projectum β), Index X (pt j) (pt i) := by
      have ci : Cut (length X) (pt i) := by rw [eq]; exact (cut_point h _).2 i.property
      obtain ⟨x, r⟩ := (index_range h l).2 ci
      obtain ⟨j, hj, rfl⟩ := (cut_iff h (projectum_le h) _).1 (r.cuts h l).1
      exact ⟨⟨j, hj⟩, r⟩
    choose f hf using index
    refine ⟨f, ?_, ?_⟩
    · intro i j lt
      exact (point_mem h _ _).1 ((hf i).reflect h l (hf j) ((point_mem h _ _).2 lt))
    · intro z
      constructor
      · intro hz
        let x := objOfMem (y := X) hz
        obtain ⟨a, t, _⟩ := index_total h l sub (show Mem x X from hz)
        obtain ⟨i, hi, rfl⟩ := (cut_iff h (projectum_le h) _).1 (t.cuts h l).2.1
        exact ⟨⟨i, hi⟩, congrArg Subtype.val (t.injective h l (hf ⟨i, hi⟩))⟩
      · rintro ⟨i, rfl⟩
        exact ((hf i).cuts h l).2.2

end OrderType
end OrdinalRecursion
