module

public import Friedberg_Muchnik_Ordinal_Recursion.Short.Spec

@[expose] public section

namespace OrdinalRecursion.Short

open Order Ordinal Schedule Priority Addresses

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : CofBelow β} {B : Base h l}
  {R : Run β} {A : Bool → Obj β → Prop} {a b c t u n m q x : StrictCofinalityIndex β}
  {U V W Z : Obj β}

namespace Base

noncomputable def owner (B : Base h l) (t : StrictCofinalityIndex β) : StrictCofinalityIndex β := by
  classical
  exact if e : B.Primary t then e.choose else start h

theorem Visit.primary (v : B.Visit a q n m) : B.Primary n := ⟨a, q, m, v⟩

theorem Visit.adjacent (v : B.Visit a q n m) :
    n < m ∧ ∀ t, n < t → m ≤ t :=
  v.2.consecutive (clock_laws _ _)

theorem Visit.reserve_eq (v : B.Visit a q n m) : next h n = m :=
  le_antisymm ((next_le h _ _).mpr v.adjacent.1) (v.adjacent.2 _ (next_gt h n))

theorem Visit.earlier (v : B.Visit a q n m) (lt : t < m) : t ≤ n :=
  le_of_not_gt fun e => lt.not_ge (v.adjacent.2 _ e)

theorem Seen.unique (e : B.Seen a t) (f : B.Seen b t) : a = b := by
  obtain ⟨q, m, _, _, _, eq, _⟩ := e
  obtain ⟨r, n, _, _, _, eq', _⟩ := f
  have z := congrArg (fun i : StrictCofinalityIndex β => first (first (first i)))
    (eq.symm.trans eq')
  simpa only [stageClock, first_pair] using z

theorem Seen.owner (e : B.Seen a t) : B.owner t = a := by
  have p : B.Primary t := ⟨a, e⟩
  simp only [Base.owner, p, ↓reduceDIte]
  exact Seen.unique p.choose_spec e

theorem decode_onto (B : Base h l) (U V w : Obj β) : ∃ q, B.Decode q U V w := by
  obtain ⟨i, e⟩ := Catalog.onto h B.cat U
  obtain ⟨j, f⟩ := Catalog.onto h B.cat V
  obtain ⟨k, g⟩ := Catalog.onto h B.cat w
  refine ⟨(stageClock h l).pair i ((stageClock h l).pair j k), ?_⟩
  simpa only [Decode, stageClock, first_pair, second_pair] using And.intro e (And.intro f g)

theorem cover (B : Base h l) (i : Bool) (e : Obj β) :
    ∃ a, (∃ n, ∀ t ≥ n, B.Enabled a t) ∧ side h (first a) = i ∧ B.descriptor a = e := by
  obtain ⟨j, u, n, lt, eq, on⟩ := B.plan.cover e
  let tag := if i then next h (start h) else start h
  have small : tag.val < B.plan.length := by
    have o := isSuccLimit_omega0.succ_lt (omega0_pos : (0 : Ordinal.{u}) < ω)
    cases i
    · exact omega0_pos.trans_le B.plan.infinite
    · exact o.trans_le B.plan.infinite
  have s : side h ((stageClock h l).pair tag j) = i := by
    simp only [side, stageClock, first_pair]
    cases i <;> simp [tag, (next_gt h (start h)).ne.symm]
  have cap := Pairing.code_lt_cardinal h B.plan.cardinal B.plan.infinite small lt
  refine ⟨(stageClock h l).pair ((stageClock h l).pair tag j) u, ⟨n, ?_⟩, ?_⟩
  · intro t nt
    simp only [Enabled, stageClock, first_pair, second_pair]
    exact ⟨cap, on t nt⟩
  · simpa only [descriptor, stageClock, first_pair, second_pair] using And.intro s eq

end Base

namespace Run

theorem Birth.unique (e : R.Birth B a t b) (f : R.Birth B a t c) : b = c := by
  rcases lt_trichotomy b c with lt | eq | lt
  · exact (f.2.2.2 b lt e.2.1 e.2.2.1).elim
  · exact eq
  · exact (e.2.2.2 c lt f.2.1 f.2.2.1).elim

theorem Birth.later (e : R.Birth B a b b) (bt : b ≤ t) (w : R.Survives a b t) :
    R.Birth B a t b := by
  refine ⟨bt, e.2.1, w, ?_⟩
  intro s sb seen p
  exact e.2.2.2 s sb seen (fun v sv vb => p v sv (vb.trans_le bt))

theorem choose_birth (R : Run β) (p : B.Seen a t) : ∃ b, R.Birth B a t b := by
  let F := {b : StrictCofinalityIndex β | b ≤ t ∧ B.Seen a b ∧ R.Survives a b t}
  have ne : F.Nonempty := ⟨t, le_rfl, p, fun _ lt gt => (lt_asymm lt gt).elim⟩
  obtain ⟨b, ⟨bt, seen, w⟩, min⟩ := wellFounded_lt.has_min F ne
  exact ⟨b, bt, seen, w, fun u ub p f => min _ ⟨ub.le.trans bt, p, f⟩ ub⟩

namespace Local

variable (p : Local B R A)
include p

theorem no_finish (hp : B.Primary t) (f : R.finish a b t U V) : False :=
  (p.reserve _ _ _ _ _ f).2.2.2 hp

theorem no_injury (hp : B.Primary t) : ¬ R.Injury a t := by
  rintro ⟨_, _, _, _, f, _⟩
  exact p.no_finish hp f

theorem at_birth (e : R.Birth B a t b) : R.Birth B a b b := by
  refine ⟨le_rfl, e.2.1, fun _ lt gt => (lt_asymm lt gt).elim, ?_⟩
  intro s sb seen survive
  apply e.2.2.2 s sb seen
  intro v sv vt
  rcases lt_trichotomy v b with lt | rfl | lt
  · exact survive v sv lt
  · exact p.no_injury ⟨a, e.2.1⟩
  · exact e.2.2.1 v lt vt

theorem born_of_finish (f : R.finish a b m U V) :
    R.Birth B a b b ∧ B.owner b = a ∧ b < m ∧ R.Survives a b m := by
  obtain ⟨⟨_, n, v, e, _⟩, _⟩ := p.reserve _ _ _ _ _ f
  refine ⟨p.at_birth e, e.2.1.owner, e.1.trans_lt v.adjacent.1, ?_⟩
  intro u bu um
  rcases (v.earlier um).eq_or_lt with rfl | lt
  · exact p.no_injury v.primary
  · exact e.2.2.1 _ bu lt

theorem time_lt (f : R.finish a b t U V) (v : B.Visit x q n m) (lt : t < m) : t < n :=
  (v.earlier lt).lt_of_ne fun eq => p.no_finish (eq.symm ▸ v.primary) f

theorem erased (f : R.finish a b t U V) (g : R.finish a c m W Z) (lt : t < m) :
    ∃ v, t < v ∧ v < m ∧ R.Injury a v := by
  obtain ⟨⟨q, n, v, birth, clear, _⟩, _⟩ := p.reserve _ _ _ _ _ g
  have tn := p.time_lt f v lt
  have ct : t < c := by
    apply lt_of_not_ge
    intro le
    rcases le.eq_or_lt with rfl | t'
    · exact p.no_finish ⟨a, birth.2.1⟩ f
    · exact clear ⟨t, t', tn, b, U, V, f⟩
  obtain ⟨start, _, bt, live⟩ := p.born_of_finish f
  by_contra bad
  apply birth.2.2.2 b (bt.trans ct) start.2.1
  intro s bs sn
  rcases lt_trichotomy s t with st | rfl | ts
  · exact live _ bs st
  · rintro ⟨x, d, P, N, e, j⟩
    have eq := p.unique _ _ _ _ _ _ _ _ _ f e
    exact j.ne (congrArg first eq.symm)
  · exact fun inj => bad ⟨s, ts, sn.trans v.adjacent.1, inj⟩

theorem unfinished (e : R.Birth B a t b)
    (no : ∀ s, s < t → ∀ U V, ¬R.finish a b s U V) : R.Unfinished a b t := by
  rintro ⟨s, bs, st, c, U, V, f⟩
  obtain ⟨⟨_, n, v, u, _⟩, _⟩ := p.reserve _ _ _ _ _ f
  have bn := v.earlier bs
  have birth := (p.at_birth e).later bn (fun y by' yn =>
    e.2.2.1 y by' (yn.trans (v.adjacent.1.trans st)))
  obtain rfl := u.unique birth
  exact no _ st _ _ f

end Local
end Run

end OrdinalRecursion.Short

end
