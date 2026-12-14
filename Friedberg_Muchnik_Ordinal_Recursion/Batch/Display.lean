module

public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Cover
public import Friedberg_Muchnik_Ordinal_Recursion.Single.Blockers

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L : ObjRel4 β} {O : ObjRel4 β} {P : ObjRel4 β} {C A : ObjRel5 β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

variable {D : Machine h l E T Rq U} {g : Obj β} {δ γ : Ordinal.{u}}

noncomputable def clip (h : IsSuccLimit β) (l : CofBelow β) (X : Obj β) :=
  meet X (point h (l.proper h))

theorem mem_clip (h : IsSuccLimit β) (l : CofBelow β) :
    Mem y (clip h l X) ↔ Mem y X ∧ Cut (projectum β) y := mem_meet

theorem clip_below (h : IsSuccLimit β) (l : CofBelow β) (X : Obj β) :
    OrderType.Below (clip h l X) :=
  fun _ m => ((mem_clip h l (y := objOfMem (y := clip h l X) m)).mp m).2

def InitialPoint (h : IsSuccLimit β) (l : CofBelow β) (X g y : Obj β) : Prop :=
  ∃ v, Mem v g ∧ OrderType.Index (clip h l X) y v

theorem bounded_initialPoint (h : IsSuccLimit β) (l : CofBelow β)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {f a b : Γ → Obj β}
    (hx : Simple v f) (hg : Simple v a) (hy : Term v b) :
    Bounded Mem v (fun w => InitialPoint h l (f w) (a w) (b w)) :=
  hg.bex (Simple.index h l (hx.lift.meet (Term.param (point h (l.proper h))).simple)
    hy.lift.simple Term.last.simple)

theorem first_below (h : IsSuccLimit β) (l : CofBelow β)
    {O : Obj β → Prop} {F : Obj β → Obj β → Prop}
    (n : Native2 Mem F) (one : ∀ k x y, F k x → F k y → x = y)
    (onto : ∀ x, O x → ∃ k, Cut δ k ∧ F k x)
    (lt : δ < γ) (hp : γ < projectum β) (mc : MCardinal β γ)
    (first : FirstOutside O X y) : InitialPoint h l X (point h mc.1) y := by
  obtain ⟨a, u, _⟩ := OrderType.index_total h l (clip_below h l X)
    ((mem_clip h l).mpr ⟨first.2.1, first.1⟩)
  refine ⟨a, ?_, u⟩
  by_contra bad
  let J := fun k b => ∃ x, F k x ∧ OrderType.Index (clip h l X) x b
  have nj : Native2 Mem J := by
    have q := @Term.coord (Obj β) 2
    exact ((n.apply (q 0).lift .last).conj
      (.matrix (OrderType.bounded_index h l (.param (clip h l X)) .last (q 1).lift))).ex
  apply Single.no_short_listing h l lt hp mc nj
  · rintro _ _ _ ⟨_, f, m⟩ ⟨_, g, t⟩
    obtain rfl := one _ _ _ f g
    exact m.unique h l t
  intro i hi
  have ca := (u.cuts h l).2.1
  have cg : Cut (projectum β) (point h mc.1) := (cut_point h _).mpr hp
  have ia : Mem i a := by
    rcases OrderType.compare h ca cg with m | eq | m
    · exact (bad m).elim
    · rw [eq]; exact hi
    · exact ((isOrdinal_toZFSet _).mem ca).isTransitive.mem_trans hi m
  obtain ⟨x, xy, v⟩ := ((OrderType.index_eq h l).mp u).2.2.2.2.2 i ia
  have inside := first.2.2.2 x xy ((mem_clip h l).mp (v.cuts h l).2.2).1
  obtain ⟨k, hk, g⟩ := onto _ inside
  exact ⟨k, hk, x, g, v⟩

def Raise (a b : Obj β) := Graph (projectum β) (cardinalBound β) a b

theorem raise_exists (h : IsSuccLimit β) (l : CofBelow β) (ca : Cut (projectum β) a) :
    ∃ b, Raise a b :=
  ((l.cardinalBound_internal h).native.totalOn h _ ca).exists

theorem Raise.spec (h : IsSuccLimit β) (l : CofBelow β) (g : Raise a b) :
    ∃ δ, ∃ hd : δ < projectum β, MCardinal β δ ∧ ω ≤ δ ∧ Cut δ a ∧
      b = point h (hd.trans (l.proper h)) := by
  obtain ⟨i, hi, x, y⟩ := g
  obtain ⟨f, p, w, c⟩ := l.cardinalBound_spec h hi
  have bd := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt f)
  exact ⟨_, p, c, w, mem_toZFSet_iff.mpr ⟨_, bd, x⟩, Subtype.ext y.symm⟩

theorem Raise.cut (h : IsSuccLimit β) (l : CofBelow β) (g : Raise a b) : Cut (projectum β) b := by
  obtain ⟨_, t, _, _, _, rfl⟩ := g.spec h l
  exact (cut_point h _).mpr t

theorem Raise.mem (h : IsSuccLimit β) (l : CofBelow β) (g : Raise a b) : Mem a b := by
  obtain ⟨_, _, _, _, t, rfl⟩ := g.spec h l
  exact t

theorem prior_display (e : Presentation E) (s : RegularScale β T)
    (pg : Programs h Rq Rs V) (v : Names h l n G) (bd : Bounds E T n G a)
    (m : Raise a b) (q : Raise b g)
    (first : FirstOutside (Previous D z G i) X y) : InitialPoint h l X g y := by
  obtain ⟨δ, hδ, c, w, small, rfl⟩ := m.spec h l
  obtain ⟨γ, hγ, f, _, lt, rfl⟩ := q.spec h l
  exact first_below h l (listing_native D e z G i) (fun _ _ _ => listing_unique e s pg v)
    (fun _ => listed e v bd hδ.le c w small) ((cut_point h _).mp lt) hγ f first

end

end OrdinalRecursion.Batch
