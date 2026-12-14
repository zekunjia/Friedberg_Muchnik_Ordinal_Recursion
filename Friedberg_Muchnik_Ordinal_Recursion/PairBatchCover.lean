module

public import Friedberg_Muchnik_Ordinal_Recursion.PairBatchHistory
import Mathlib.Tactic.FinCases

namespace OrdinalRecursion.Batch

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β : Ordinal.{u}} {E U : Obj β → Obj β → Prop} {h : IsSuccLimit β} {l : CofBelow β}
  {T : Ordinal.{u} → Ordinal.{u}} {Rq Rs : Operation β} {V : Display β}
  {L : Single.LiveMap β} {O : Omissions β} {P : Single.Instruction β} {C A : Single.Checked β}
  {z n G i j k r χ B X Y W S H F a b t u w x y : Obj β}

variable {D : Machine h l E T Rq U} {δ : Ordinal.{u}}

def Previous (D : Machine h l E T Rq U) (z G i y : Obj β) : Prop :=
  y = oneObj h ∨ ∃ m X j u, Single.Prior E G m X ∧ Raw D (Eval.pair i z) X j u y

theorem previous_native (D : Machine h l E T Rq U) (e : Presentation E) :
    Native4 Mem (Previous D) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have args := @Term.coord (Obj β) 4
  have z := (args 0).lift.lift.lift.lift
  have G := (args 1).lift.lift.lift.lift
  have i := (args 2).lift.lift.lift.lift
  have y := (args 3).lift.lift.lift.lift
  have m := (Term.last (v := (coords (α := Obj β) 4))).lift.lift.lift
  have X := (Term.last (v := (Bind (coords (α := Obj β) 4)))).lift.lift
  have j := (Term.last (v := (Bind (Bind (coords (α := Obj β) 4))))).lift
  have u := (Term.last (v := (Bind (Bind (Bind (coords (α := Obj β) 4))))))
  have p := (Single.prior_native e).apply G m X
  have r := Single.Native5_simple (raw_native D) (Eval.simple_pair i.simple z.simple)
    X.simple j.simple u.simple y.simple
  exact (SigmaOne.matrix (Bounded.eq (args 3) (.param (oneObj h)))).disj
    (p.conj r).ex.ex.ex.ex

theorem previous_below (v : Previous D z G i y) : Cut (projectum β) y := by
  rcases v with rfl | ⟨_, _, _, _, _, _, _, _, _, m⟩
  · exact (cut_point h _).mpr ((projectum_limit h).succ_lt (projectum_limit h).pos)
  · exact m.below

def Tagged (h : IsSuccLimit β) (k m j u : Obj β) :=
  ∃ x y, Reads (projectum β) k (oneObj h) x ∧ Reads (projectum β) x m y ∧
    Reads (projectum β) y j u

theorem Tagged.unique {m m' j' u' : Obj β} (f : Tagged h k m j u) (g : Tagged h k m' j' u') :
    m = m' ∧ j = j' ∧ u = u' := by
  obtain ⟨_, _, a, b, c⟩ := f
  obtain ⟨_, _, d, e, f⟩ := g
  obtain rfl := (a.determines d).2
  obtain ⟨rfl, rfl⟩ := b.determines e
  exact ⟨rfl, c.determines f⟩

theorem Tagged.other {m : Obj β} (f : Tagged h k m j u)
    (g : Reads (projectum β) k (zeroObj h) (zeroObj h)) : False := by
  obtain ⟨_, _, a, _⟩ := f
  exact zero_ne_one h (g.determines a).1

theorem tagged_native (h : IsSuccLimit β) (l : CofBelow β) : Native4 Mem (Tagged h) := by
  have args := @Term.coord (Obj β) 4
  have k := (args 0).lift.lift
  have m := (args 1).lift.lift
  have j := (args 2).lift.lift
  have u := (args 3).lift.lift
  have x := (Term.last (v := (coords (α := Obj β) 4))).lift
  have y := (Term.last (v := (Bind (coords (α := Obj β) 4))))
  have hp := l.proper h
  exact (SigmaOne.matrix ((bounded_reads h hp k (.param (oneObj h)) x).conj
    ((bounded_reads h hp x m y).conj (bounded_reads h hp y j u)))).ex.ex

theorem read_inside (h : IsSuccLimit β) (lt : δ ≤ projectum β)
    (mc : MCardinal β δ) (hw : ω ≤ δ) (x : Cut δ a) (y : Cut δ b) :
    ∃ k, Cut δ k ∧ Reads (projectum β) k a b := by
  obtain ⟨i, hi, rfl⟩ := (cut_iff h mc.1.le a).mp x
  obtain ⟨j, hj, rfl⟩ := (cut_iff h mc.1.le b).mp y
  have g := code_lt_cardinal h mc hw hi hj
  exact ⟨point h (g.trans mc.1), (cut_point h _).mpr g,
    (reads_point h _ _ _).mpr ⟨g.trans_le lt, rfl⟩⟩

def Listing (D : Machine h l E T Rq U) (z G i k y : Obj β) : Prop :=
  (Reads (projectum β) k (zeroObj h) (zeroObj h) ∧ y = oneObj h) ∨
    ∃ m X j u, Tagged h k m j u ∧ Single.Prior E G m X ∧ Raw D (Eval.pair i z) X j u y

theorem listing_native (D : Machine h l E T Rq U) (e : Presentation E) (z G i : Obj β) :
    Native2 Mem (Listing D z G i) := by
  let : Nonempty (Obj β) := ⟨zeroObj h⟩
  have args := @Term.coord (Obj β) 2
  have k := (args 0).lift.lift.lift.lift
  have y := (args 1).lift.lift.lift.lift
  have m := (Term.last (v := (coords (α := Obj β) 2))).lift.lift.lift
  have X := (Term.last (v := (Bind (coords (α := Obj β) 2)))).lift.lift
  have j := (Term.last (v := (Bind (Bind (coords (α := Obj β) 2))))).lift
  have u := (Term.last (v := (Bind (Bind (Bind (coords (α := Obj β) 2))))))
  have f := (tagged_native h l).apply k m j u
  have g := (Single.prior_native e).apply (.param G) m X
  have r := (raw_native D).apply (.param (Eval.pair i z)) X j u y
  have first := (bounded_reads h (l.proper h) (args 0) (.param (zeroObj h)) (.param (zeroObj h))).conj
    (.eq (args 1) (.param (oneObj h)))
  exact (SigmaOne.matrix first).disj (f.conj (g.conj r)).ex.ex.ex.ex

theorem listing_unique (e : Presentation E) (s : RegularScale β T)
    (pg : Programs h Rq Rs V) (v : Names h l n G)
    (a : Listing D z G i k x) (b : Listing D z G i k y) : x = y := by
  rcases a with ⟨a, rfl⟩ | ⟨m, X, j, u, a, p, _, _, _, _, r⟩ <;>
    rcases b with ⟨b, rfl⟩ | ⟨_, _, _, _, b, q, _, _, _, _, t⟩
  · rfl
  · exact (b.other a).elim
  · exact (a.other b).elim
  · obtain ⟨rfl, rfl, rfl⟩ := a.unique b
    obtain rfl := (v.prior e p).2 _ q
    exact r.unique e s pg t

theorem listed (e : Presentation E) (v : Names h l n G) (bd : Bounds E T n G a)
    (lt : δ ≤ projectum β) (mc : MCardinal β δ) (hw : ω ≤ δ)
    (small : Cut δ a) (g : Previous D z G i y) :
    ∃ k, Cut δ k ∧ Listing D z G i k y := by
  have ord := (isOrdinal_toZFSet δ).isTransitive
  have zero : Cut δ (zeroObj h) := (cut_point h _).mpr (mc.isSuccLimit h hw).pos
  rcases g with rfl | ⟨m, X, j, u, p, r⟩
  · obtain ⟨k, hk, t⟩ := read_inside h lt mc hw zero zero
    exact ⟨k, hk, .inl ⟨t, rfl⟩⟩
  · have nδ := ord.mem_trans bd.2.1 small
    have mδ : Cut δ m := ord.mem_trans (v.prior e p).1 nδ
    have cap := ord.mem_trans ((bd.2.2 m X p).1 r.1) small
    have one : Cut δ (oneObj h) :=
      (cut_point h _).mpr ((mc.isSuccLimit h hw).succ_lt (mc.isSuccLimit h hw).pos)
    obtain ⟨b, hb, c⟩ := read_inside h lt mc hw (ord.mem_trans r.2.1 cap) (ord.mem_trans r.2.2.1 cap)
    obtain ⟨d, hd, f⟩ := read_inside h lt mc hw mδ hb
    obtain ⟨k, hk, g⟩ := read_inside h lt mc hw one hd
    exact ⟨k, hk, .inr ⟨m, X, j, u, ⟨d, b, g, f, c⟩, p, r⟩⟩

theorem listing_range (m : Listing D z G i k y) : Previous D z G i y := by
  rcases m with ⟨_, v⟩ | ⟨m, X, j, u, _, p, r⟩
  · exact .inl v
  · exact .inr ⟨m, X, j, u, p, r⟩

theorem cover (D : Machine h l E T Rq U) (e : Presentation E) (s : RegularScale β T)
    (pg : Programs h Rq Rs V) (v : Names h l n G) (z i : Obj β) :
    Cover (Previous D z G i) := by
  obtain ⟨a, bd⟩ := bounds_exists h e s v
  obtain ⟨m, hm, eq⟩ := mem_toZFSet_iff.mp bd.1
  obtain ⟨δ, hδ, gt, hw, mc⟩ := l.unbounded_cardinals h hm
  have ca : Cut δ a := mem_toZFSet_iff.mpr ⟨m, gt, eq⟩
  let F := fun k y => Cut δ k ∧ Listing D z G i k y
  have nn : Native2 Mem F :=
    (SigmaOne.matrix (Bounded.cut h mc.1.le (.coord 0))).conj (listing_native D e z G i)
  exact ⟨δ, hδ, F, nn, fun _ _ m => m.1,
    fun _ _ _ a b => listing_unique e s pg v a.2 b.2,
    fun y => ⟨listed e v bd hδ.le mc hw ca, fun ⟨_, _, m⟩ => listing_range m⟩⟩

theorem environment (D : Machine h l E T Rq U) (e : Presentation E)
    (s : RegularScale β T) (pg : Programs h Rq Rs V) :
    Environment h l D.Lives (Previous D) :=
  ⟨D.live_map, previous_native D e, fun z _ _ i v => cover D e s pg v z i, fun _ _ _ _ => previous_below⟩

end

end OrdinalRecursion.Batch
