module

public import Friedberg_Muchnik_Ordinal_Recursion.Batch.Events
public import Friedberg_Muchnik_Ordinal_Recursion.Regular.Bounds
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.RegularMatchSpec
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.TameStages

@[expose] public section

namespace OrdinalRecursion.Splitting.RegularBatch

open Ordinal Order High Eval Batch

universe u
variable {β : Ordinal.{u}} {h : IsSuccLimit β} {l : sigmaOneCof β < projectum β}
  {E U : Obj β → Obj β → Prop} {Rq Rs : ObjRel5 β} {V : ObjRel3 β}
  {L P F : ObjRel4 β} {z n G B a b x t W j i k Q X Y R w S K r : Obj β}
  {T : Ordinal.{u} → Ordinal.{u}}

def Least (X a : Obj β) :=
  Cut (projectum β) a ∧ Included X a ∧ ∀ b, Mem b a → ¬ Included X b

theorem Least.unique (e : Least X a) (f : Least X b) : a = b := by
  rcases Tame.compare e.1 f.1 with d|d|d
  · exact (f.2.2 _ d e.2.1).elim
  · exact d
  · exact (e.2.2 _ d f.2.1).elim

theorem least_exists (e : ¬ RegularMatch.Wide X) : ∃ a, Least X a := by
  unfold RegularMatch.Wide at e
  push Not at e
  obtain ⟨a, ⟨c, u⟩, m⟩ := (InvImage.wf (fun a : Obj β => a.val) ZFSet.mem_wf).has_min
    {a | Cut (projectum β) a ∧ Included X a} e
  exact ⟨a, c, u, fun b t p => m b ⟨c.of_mem t, p⟩ t⟩

theorem least_bounded (h : IsSuccLimit β)
    {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {f g : Γ → Obj β}
    (u : Simple v f) (t : Term v g) : Bounded Mem v (fun w => Least (f w) (g w)) :=
  (Bounded.cut h (projectum_le h) t).conj ((bounded_included u t.simple).conj
    (.ball t (bounded_included u.lift Term.last.simple).neg))

def Restriction (h : IsSuccLimit β) (Rq Rs : ObjRel5 β) (L : ObjRel4 β) (z B x a : Obj β) :=
  Mem (fst x) (fst B) ∧ Mem (field 1 x) (fst B) ∧ ∃ i W U X,
    Rq B (fst x) (zeroObj h) i W ∧ Rs B (field 1 x) (zeroObj h) i U ∧
    L z i (tripleTail x) X ∧ Least (meet (meet W U) X) a

theorem restriction_native (p : Programs h Rq Rs V) (m : Single.Live h (projectum β) L) :
    Native4 Mem (Restriction h Rq Rs L) := by
  have q := @Term.coord (Obj β) 4
  have i := (Term.last (v := coords (α := Obj β) 4)).lift.lift.lift
  have W := (Term.last (v := Bind (coords (α := Obj β) 4))).lift.lift
  have U := (Term.last (v := Bind (Bind (coords (α := Obj β) 4)))).lift
  have X := Term.last (v := Bind (Bind (Bind (coords (α := Obj β) 4))))
  have B := (q 1).lift.lift.lift.lift.simple
  have b := simple_fst (q 1).simple
  have j := simple_fst (q 2).simple
  have k := simple_field 1 (q 2).simple
  have t := simple_snd (simple_snd (q 2).lift.lift.lift.lift.simple)
  have r := Single.native5_simple p.request B j.lift.lift.lift.lift
    (Term.param (zeroObj h)).simple i.simple W.simple
  have s := Single.native5_simple p.restraint B k.lift.lift.lift.lift
    (Term.param (zeroObj h)).simple i.simple U.simple
  have g := m.native.on_simple (q 0).lift.lift.lift.lift.simple i.simple t X.simple
  have d := least_bounded h ((W.simple.meet U.simple).meet X.simple) (q 3).lift.lift.lift.lift
  exact (SigmaOne.matrix (j.mem b)).conj ((SigmaOne.matrix (k.mem b)).conj
    (r.conj (s.conj (g.conj (.matrix d)))).ex.ex.ex.ex)

theorem zero_index (h : IsSuccLimit β) : Cut (projectumCof β) (zeroObj h) :=
  (cut_point h _).mpr (projectumCof_limit h).pos

theorem restriction_single (p : Programs h Rq Rs V) (m : Single.Live h (projectum β) L)
    (q : Prepared B) (z : Obj β) : Regular.Functional (Restriction h Rq Rs L z B) := by
  rintro x a b ⟨j, k, i, W, U, X, u, r, g, l⟩ ⟨_, _, i', W', U', X', u', r', g', l'⟩
  obtain ⟨rfl, rfl⟩ := p.request_unique _ _ _ _ _ _ _ q j (zero_index h) u u'
  obtain rfl := (p.restraint_unique _ _ _ _ _ _ _ q k (zero_index h) r r').2
  obtain rfl := (m.total _ _ _ (m.time _ _ _ _ g)).unique g g'
  exact l.unique l'

def Enough (h : IsSuccLimit β) (Rq Rs : ObjRel5 β) (L : ObjRel4 β) (z B b : Obj β) :=
  Cut (projectum β) b ∧ Mem (fst B) b ∧
    ∀ x a, Restriction h Rq Rs L z B x a → Mem a b

theorem enough_reject (p : Programs h Rq Rs V) (m : Single.Live h (projectum β) L) :
    Native3 Mem (fun z B b => ¬ Enough h Rq Rs L z B b) := by
  let _ : Nonempty (Obj β) := ⟨zeroObj h⟩
  have c := @Term.coord (Obj β) 3
  have x := (Term.last (v := coords (α := Obj β) 3)).lift
  have n := (restriction_native p m).apply (c 0).lift.lift (c 1).lift.lift x .last
  have bad := n.conj (.matrix (.neg (.mem .last (c 2).lift.lift)))
  have d := Bounded.cut h (projectum_le h) (c 2)
  have t := (simple_fst (c 1).simple).mem (c 2).simple
  exact ((SigmaOne.matrix d.neg).disj ((SigmaOne.matrix t.neg).disj bad.ex.ex)).congr
    (by intro w; simp only [Enough, not_and_or, not_forall, exists_prop])

theorem enough_exists (l : sigmaOneCof β < projectum β) (hd : projectumCof β = projectum β)
    (p : Programs h Rq Rs V) (m : Single.Live h (projectum β) L)
    (q : Prepared B) (z : Obj β) : ∃ b, Enough h Rq Rs L z B b := by
  obtain ⟨γ, g, eq⟩ := mem_toZFSet_iff.mp (q.cut h)
  have cl : ClosedPairs (projectum β) := fun _ _ => Pairing.code_lt_projectum h
  obtain ⟨δ, d, t, v⟩ := cl.above
    ((omega0_le_of_isSuccLimit (sigmaOneCof_limit h)).trans_lt l) (max_lt g l)
  have n := (restriction_native p m).apply (.param z) (.param B)
    (@Term.coord (Obj β) 2 0) (.coord 1)
  obtain ⟨α, a, u⟩ := Regular.small_bound h hd d t n (restriction_single p m q z)
  obtain ⟨b, c, y, f⟩ := Regular.above h (q.cut h)
    ((cut_point h (a.trans_le (projectum_le h))).mpr a)
  refine ⟨b, c, y, fun x r s => ?_⟩
  obtain ⟨j, k, i, W, U, X, rq, rs, e, w⟩ := s
  have sm {ρ : Ordinal.{u}} {x : Obj β} (w : ρ < δ) (p : Cut ρ x) : x.val ∈ S δ := by
    obtain ⟨j, v, h⟩ := mem_toZFSet_iff.mp p
    rw [← h]
    exact (toZFSet_mem_S t).mpr (v.trans w)
  have left (x : Obj β) (p : Mem x (fst B)) : x.val ∈ S δ :=
    sm ((le_max_left _ _).trans_lt v) (by unfold Cut; rw [eq]; exact p)
  let x' := triple (fst x) (field 1 x) (tripleTail x)
  have small : x'.val ∈ S δ := pair_mem_S (left _ j)
    (pair_mem_S (left _ k) (sm ((le_max_right _ _).trans_lt v) (m.time _ _ _ _ e)))
  have r' : Restriction h Rq Rs L z B x' r := by
    simp only [x', triple, Restriction, tripleTail, field, fst_pair, snd_pair]
    exact ⟨j, k, i, W, U, X, rq, rs, e, w⟩
  exact ((ZFSet.isOrdinal_toZFSet _).mem c).isTransitive.mem_trans (u _ _ small w.1 r') f

end OrdinalRecursion.Splitting.RegularBatch
