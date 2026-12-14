module

public import Friedberg_Muchnik_Ordinal_Recursion.EqualCase.Rule
public import Friedberg_Muchnik_Ordinal_Recursion.OrderType.Enumeration

namespace OrdinalRecursion.EqualCase

@[expose] public section

open Ordinal Order ZFSet High

universe u
variable {β : Ordinal.{u}} {E F : Obj β → Obj β → Prop}
  {i j x y r s : Obj β}

structure Schedule (E F : Obj β → Obj β → Prop) : Prop where
  native : Native2 Mem F
  total : TotalOn (projectum β) F
  domain : ∀ i r, F i r → Cut (projectum β) i
  values : ∀ i r, F i r → ∃ H, Request E i H r
  earlier : ∀ i j r s, F i r → F j s → Mem i j → Mem (snd r) (start s)

theorem schedule (h : IsSuccLimit β) (eq : sigmaOneCof β = projectum β) (lt : projectum β < β)
    (e : Presentation E) : ∃ F, Schedule E F := by
  obtain ⟨A, n, one, sub, dom⟩ := choose_rule h lt e
  have t : NativeRun.Total A :=
    fun z i H v => dom z i H (request_exists h eq e one sub v)
  let z := (ops h).empty
  refine ⟨NativeRun.Value A z, (NativeRun.value_native h n).apply (.param z) (.coord 0) (.coord 1),
    eq ▸ NativeRun.values h n one t z, ?_, ?_, ?_⟩
  · rintro i _ ⟨_, v, _⟩
    exact eq ▸ v.2.1
  · rintro i r ⟨H, _, a⟩
    exact ⟨H, sub _ _ _ _ a⟩
  · rintro i j r s g ⟨H, v, a⟩ m
    obtain ⟨_, _, _, _, _, _, prev, _⟩ := sub _ _ _ _ a
    have row := (v.exact one (Eval.pair i r)).mpr ⟨i, m, r, g, rfl⟩
    have b := prev _ row
    rwa [snd_pair] at b

namespace Schedule

variable (q : Schedule E F)
include q

theorem facts (g : F i r) :
    Mem i (start r) ∧ Mem (start r) (middle r) ∧ Mem (middle r) (snd r) ∧
    Cut (projectum β) (snd r) := by
  obtain ⟨_, _, _, a, b, c, d, _⟩ := q.values i r g
  exact ⟨a, b, c, d⟩

def Slot (r x : Obj β) : Prop := x = start r ∨ x = middle r ∨ x = snd r

theorem separate (g : F i r) (f : F j s) (m : Mem i j)
    (xslot : Slot r x) (yslot : Slot s y) : Mem x y := by
  obtain ⟨_, a, b, c⟩ := q.facts g
  obtain ⟨_, a', b', c'⟩ := q.facts f
  have k := Cut.of_mem c' b'
  have l := Cut.of_mem k a'
  have e := q.earlier i j r s g f m
  have u : Mem x (start s) := by
    rcases xslot with rfl | rfl | rfl
    · exact trans l (trans c a b) e
    · exact trans l b e
    · exact e
  rcases yslot with rfl | rfl | rfl
  · exact u
  · exact trans k u a'
  · exact trans c' (trans k u a') b'

theorem overlap (h : IsSuccLimit β) (g : F i r) (f : F j s)
    (u : Slot r x) (w : Slot s x) : i = j ∧ r = s := by
  have ci := q.domain i r g
  rcases OrderType.compare h ci (q.domain j s f) with m | rfl | m
  · exact (irreflexive x (q.separate g f m u w)).elim
  · exact ⟨rfl, (q.total _ ci).unique g f⟩
  · exact (irreflexive x (q.separate f g m w u)).elim

theorem placement (h : IsSuccLimit β) (e : Presentation E) : Placement F := by
  refine ⟨q.native, q.total, q.domain, fun _ _ g => (q.facts g).2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i r g m
    obtain ⟨a, b, d, c⟩ := q.facts g
    exact irreflexive _
      (trans c (trans (Cut.of_mem c d) (trans (Cut.of_mem (Cut.of_mem c d) b) m a) b) d)
  · rintro _ ⟨i, r, g, _, rfl⟩
    obtain ⟨_, a, b, c⟩ := q.facts g
    exact Cut.of_mem (Cut.of_mem c b) a
  · rintro i r g ⟨j, s, f, _, k⟩
    obtain ⟨rfl, rfl⟩ := q.overlap h g f (x := snd r) (.inr (.inr rfl)) (.inl k.symm)
    obtain ⟨_, a, b, c⟩ := q.facts g
    exact irreflexive _ (show Mem (snd r) (snd r) by
      exact trans c (k ▸ a) b)
  · intro i j r s g f k
    exact (q.overlap h g f (x := snd r) (.inr (.inr rfl)) (.inr (.inr k))).1
  · intro X big
    obtain ⟨i, u⟩ := e.list.onto X
    obtain ⟨r, g, _⟩ := q.total i (e.list.domain i X u)
    obtain ⟨_, Y, w, a, b, d, _, _, hit⟩ := q.values i r g
    obtain rfl := e.list.single _ _ _ u w
    obtain ⟨pos, neg⟩ := hit big
    refine ⟨start r, middle r, pos, ⟨i, r, g, a, rfl⟩, neg, ?_, ?_⟩
    · rintro ⟨j, s, f, _, k⟩
      obtain ⟨rfl, rfl⟩ := q.overlap h g f (x := middle r) (.inr (.inl rfl)) (.inl k.symm)
      exact irreflexive _ (show Mem (middle r) (middle r) by rw [k] at b; exact b)
    · intro j s f k
      obtain ⟨rfl, rfl⟩ := q.overlap h g f (x := middle r) (.inr (.inl rfl)) (.inr (.inr k.symm))
      rw [k] at d
      exact irreflexive _ d

end Schedule

theorem identity_placement (h : IsSuccLimit β) (eq : projectum β = β) :
    ∃ F : Obj β → Obj β → Prop, Placement F := by
  let F := fun i r : Obj β => Cut (projectum β) i ∧ r = Eval.leftTriple i i i
  have off (x : Obj β) : ¬ Mark F x := by
    rintro ⟨i, _, ⟨_, rfl⟩, m, rfl⟩
    rw [start_record] at m
    exact irreflexive _ m
  refine ⟨F, ?_, fun i c => ⟨_, ⟨c, rfl⟩, fun _ a => a.2⟩, fun _ _ g => g.1, ?_, ?_,
    fun x m => (off x m).elim, fun _ _ _ => off _, ?_, ?_⟩
  · have i := @Term.coord (Obj β) 2 0
    have r := @Term.coord (Obj β) 2 1
    exact .matrix ((Bounded.cut h (projectum_le h) i).conj
      (r.simple.eq (Eval.simple_pair (Eval.simple_pair i.simple i.simple) i.simple)))
  · rintro i _ ⟨c, rfl⟩
    rwa [snd_record]
  · rintro i _ ⟨_, rfl⟩
    rw [snd_record]
    exact irreflexive i
  · rintro i j _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ u
    rwa [snd_record, snd_record] at u
  · intro X big
    obtain ⟨a, ha, bound⟩ := internal_bound h X
    have cp : Cut (projectum β) (point h ha) := (cut_point h _).mpr (ha.trans_eq eq.symm)
    obtain ⟨x, c, m, u⟩ := big _ cp
    obtain ⟨k, hk, rfl⟩ := (cut_iff h (projectum_le h) x).mp c
    exact ((bound k u).not_ge ((point_mem h _ _).mp m).le).elim

theorem placement_exists (h : IsSuccLimit β) (eq : sigmaOneCof β = projectum β)
    (e : Presentation E) :
    ∃ F : Obj β → Obj β → Prop, Placement F := by
  rcases (projectum_le h).eq_or_lt with full | lt
  · exact identity_placement h full
  obtain ⟨F, q⟩ := schedule h eq lt e
  exact ⟨F, q.placement h e⟩

end

end OrdinalRecursion.EqualCase
