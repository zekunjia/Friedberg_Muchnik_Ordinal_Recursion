module

public import Friedberg_Muchnik_Ordinal_Recursion.Issue.Oracle
public import Friedberg_Muchnik_Ordinal_Recursion.Single.Genuine

namespace OrdinalRecursion.Single

@[expose] public section

open Ordinal Order ZFSet Pairing High Addresses

universe u
variable {β κ : Ordinal.{u}} {E : Obj β → Obj β → Prop} {U : Obj β → Obj β → Prop}
  {h : IsSuccLimit β} {l : CofBelow β} {hk : κ < projectum β}
  {L : ObjRel4 β} {P : ObjRel4 β} {C : ObjRel5 β}
  {z n G X Y W V j i a b t s B ν H F w u : Obj β}

open OrderType Issue.Engine

def Clash (E : Obj β → Obj β → Prop) (L : ObjRel4 β) (z i W B F k u : Obj β) : Prop :=
  ∃ j v t b U X y, Reads (projectum β) k j v ∧ TripleAt B j b t ∧
    E b U ∧ L z i t X ∧ Index (meet (meet W U) X) y v ∧ RowAt F u y

theorem clash_native (h : IsSuccLimit β) (l : CofBelow β) (e : Presentation E)
    (live : Live h κ L) (z i W B F : Obj β) : Native2 Mem (Clash E L z i W B F) := by
  have c := @Term.coord (Obj β) 2
  have j := (Term.last (v := coords (α := Obj β) 2)).lift.lift.lift.lift.lift.lift
  have v := (Term.last (v := Bind (coords (α := Obj β) 2))).lift.lift.lift.lift.lift
  have t := (Term.last (v := Bind (Bind (coords (α := Obj β) 2)))).lift.lift.lift.lift
  have b := (Term.last (v := Bind (Bind (Bind (coords (α := Obj β) 2))))).lift.lift.lift
  have U := (Term.last (v := Bind (Bind (Bind (Bind (coords (α := Obj β) 2)))))).lift.lift
  have X := (Term.last (v := Bind (Bind (Bind (Bind (Bind (coords (α := Obj β) 2))))))).lift
  have y := Term.last (v := Bind (Bind (Bind (Bind (Bind (Bind (coords (α := Obj β) 2)))))))
  have rank := bounded_reads h (l.proper h) (c 0).lift.lift.lift.lift.lift.lift.lift j v
  have slot := bounded_tripleAt (.param B) j b t
  have index := Simple.index h l (((Term.param W).simple.meet U.simple).meet X.simple)
    y.simple v.simple
  have row := Bounded.rowAt (.param F) (c 1).lift.lift.lift.lift.lift.lift.lift y
  have actual := live.native.apply (.param z) (.param i) t X
  exact ((SigmaOne.matrix rank).conj ((SigmaOne.matrix slot).conj
    ((e.native.apply b U).conj (actual.conj ((SigmaOne.matrix index).conj
      (SigmaOne.matrix row)))))).ex.ex.ex.ex.ex.ex.ex

theorem no_short_listing (h : IsSuccLimit β) (l : CofBelow β) {δ μ : Ordinal.{u}}
    (lt : δ < μ) (hp : μ < projectum β) (mc : MCardinal β μ)
    {G : Obj β → Obj β → Prop} (g : Native2 Mem G)
    (one : ∀ k x y, G k x → G k y → x = y)
    (all : ∀ x, Cut μ x → ∃ k, Cut δ k ∧ G k x) : False := by
  have db := lt.trans mc.1
  have n : Native2 Mem (fun k x => Cut δ k ∧ G k x) :=
    (SigmaOne.matrix (Bounded.cut h db.le (.coord 0))).conj g
  have target := NativeTarget.of_listing h (uniformization h) mc.1.le db.le n
    (fun _ _ e => e.1) (fun _ _ _ a b => one _ _ _ a.2 b.2) all
  exact mc.2 _ lt (target.internal_of_trace h (l.ordinal_trace h) hp (lt.trans hp))

variable {D : Machine h l hk E U} {d m y : Obj β} {A : ObjRel5 β}

theorem clash_unique (e : Presentation E) (ok : ListOK ν B)
    (r : D.Result (Eval.pair i z) s d F) :
    ∀ k u v, Clash E D.Lives z i W B F k u → Clash E D.Lives z i W B F k v → u = v := by
  rintro _ _ _ ⟨j, a, t, b, U, X, y, c, p, eu, v, g, u⟩
    ⟨_, _, _, _, _, _, _, c', p', eu', v', g', u'⟩
  obtain ⟨rfl, rfl⟩ := c.determines c'
  obtain ⟨rfl, rfl⟩ := p.unique ok p'
  obtain rfl := e.list.single _ _ _ eu eu'
  obtain rfl := (D.live_map.total z i t (p.cuts ok).2.2).unique v v'
  obtain rfl := g.injective h l g'
  exact (D.assigned_inj ((D.result_row r).mp u) ((D.result_row r).mp u')).mpr rfl

theorem least_block (fix : Fixed h l E U C A z) (g : Genuine h l E C A z (Issue.token d))
    (list : listField (Issue.token d) = B) (ok : ListOK ν B)
    (r : D.Result (Eval.pair i z) s d F) (mem : Mem y (batch h l F)) (bad : Stops E B y) :
    ∃ j b t U X, Mem j ν ∧ TripleAt B j b t ∧ E b U ∧ D.Lives z i t X ∧ Mem y U ∧ Mem y X := by
  obtain ⟨j, b, t, Y, p, e, m⟩ := bad
  let S := {s | Cause E B y s}
  obtain ⟨v, ⟨k, a, V, q, f, n⟩, mn⟩ := (InvImage.wf (fun x : Obj β => x.val) ZFSet.mem_wf).has_min
    S ⟨t, j, b, Y, p, e, m⟩
  obtain ⟨hk, _, hv⟩ := q.cuts ok
  obtain ⟨X, x, _⟩ := D.values (Eval.pair i z) v hv
  refine ⟨k, a, v, V, _, hk, q, f, ⟨X, x, rfl⟩, n, D.batch_survival r mem x ?_⟩
  intro u hu
  rw [snd_pair]
  have hc : Cut (sigmaOneCof β) u := (isOrdinal_toZFSet _).isTransitive.mem_trans hu hv
  rw [fix.at_notice hc, list]
  exact fun t => t.elim (fun z => z.2 g) (fun p => mn u p hu)

theorem free_value (e : Presentation E) (fix : Fixed h l E U C A z)
    (g : Genuine h l E C A z (Issue.token d)) (list : listField (Issue.token d) = B)
    (ok : RequestOK h κ i W ν B) (r : D.Result (Eval.pair i z) s d F)
    (req : High.field 4 d = W) (cnt : High.field 1 d = m)
    (size : Issue.Boost ν a m) (lim : Limits E D.Lives z i W ν B a)
    (inj : InjectionTable (High.field 1 d) (batch h l F) F) :
    ∃ y, Mem y (batch h l F) ∧ ¬Stops E B y := by
  by_contra! blocked
  obtain ⟨j, hj, k, hk₁, eν, ea, μ, hμ, mc, _, lt, em⟩ := size.spec h l
  apply no_short_listing h l lt hμ mc (clash_native h l e D.live_map z i W B F)
    (clash_unique e ok.2.2 r)
  intro u hu
  obtain ⟨y, mem, row⟩ := inj.1 u (by rw [cnt, em]; exact hu)
  obtain ⟨i', b, t, V, X, hi', slot, ev, live, my, mx⟩ :=
    least_block fix g list ok.2.2 r mem (blocked _ mem)
  obtain ⟨Z, v, _⟩ := D.values (Eval.pair i z) s (D.starts_info r.1).1
  have mw := (mem_meet.mp (D.batch_pool r v mem).2.1).1
  rw [req] at mw
  let H := meet (meet W V) X
  have below : Below H := below_domain h l (κ := κ) hk.le
    (fun _ h => ok.2.1 _ (mem_meet.mp (mem_meet.mp h).1).1)
  have yh : Mem y H := mem_meet.mpr ⟨mem_meet.mpr ⟨mw, my⟩, mx⟩
  obtain ⟨v', ix, _⟩ := index_total h l below yh
  have short : ¬ LongEnough H a := lim _ _ _ _ _ hi' slot ev live
  have hp := l.proper h
  have aq : a = point h (hk₁.trans hp) := Subtype.ext ea.symm
  rw [aq, longEnough_iff h l] at short
  have hv' : Cut k v' := toZFSet_subset_toZFSet_iff.mpr (lt_of_not_ge short).le
    ((index_range h l).mp ⟨_, ix⟩)
  obtain ⟨o, ho, rfl⟩ := (cut_iff h (hj.trans hp).le i').mp
    (show Cut j i' by unfold Cut; rw [eν]; exact hi')
  obtain ⟨a', ha', rfl⟩ := (cut_iff h (hk₁.trans hp).le v').mp hv'
  have sm := code_lt_rectangle ho ha'
  have bd := sm.trans (code_lt_projectum h hj hk₁)
  exact ⟨point h (bd.trans hp), (cut_point h _).mpr sm, _, _, t, b, V, X, y,
    (reads_point h _ _ _).mpr ⟨bd, rfl⟩, slot, ev, live, ix, row⟩

end

end OrdinalRecursion.Single
