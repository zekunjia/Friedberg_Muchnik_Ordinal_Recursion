module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Execute
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.AvoidStep
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.Stabilization

@[expose] public section

namespace OrdinalRecursion.Splitting.Avoid

open Ordinal Order

universe u
variable {β : Ordinal.{u}}

open Grouping
variable {μ δ γ : Ordinal.{u}} {h : IsSuccLimit β} {R : ObjRel3 β}
  {A B : Obj β → Prop} {X : Bool → Obj β → Prop} {r : Records β}
  {b : Obj β → Obj β} {y : Bool → Obj β → Obj β} {u s t x : Obj β} {i : Bool}

open High Eval
variable {a o : Obj β → Obj β} {e N V : Obj β}

theorem allOffers_native (h : IsSuccLimit β) : Native1 Mem (AllOffers h) := by
  have un : Native2 Mem (SectionOfCode h) := FixedPoint.native h (universalTable_spec h)
  have c := (@Term.coord (Obj β) 1 0).lift.lift.lift
  have k := (Term.last (v := coords (α := Obj β) 1)).lift.lift
  have P := (Term.last (v := Bind (coords (α := Obj β) 1))).lift
  have v := Term.last (v := Bind (Bind (coords (α := Obj β) 1)))
  exact ((SigmaOne.matrix (c.simple.eq (simple_triple_of_terms k P v))).conj
    (un.on_simple k.simple (simple_pair P.simple v.simple))).ex.ex.ex

theorem priority_compare {j : Bool} {v : Obj β} (cu : Cut μ u) (cv : Cut μ v)
    (p : ¬ Earlier i u j v) : (i = j ∧ u = v) ∨ Earlier j v i u := by
  rcases Tame.compare cu cv with m | rfl | m
  · exact (p (.inl m)).elim
  · cases i <;> cases j
    · exact .inl ⟨rfl, rfl⟩
    · exact (p (.inr ⟨rfl, rfl, rfl⟩)).elim
    · exact .inr (.inr ⟨rfl, rfl, rfl⟩)
    · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl m)

namespace Execution

variable (g : Execution h μ R a b o)

theorem progress (op : Approx (AllOffers h) o) (le : μ ≤ β)
    (i : Bool) (u e N V : Obj β) (cu : Cut μ u) (sec : SectionOfCode h e (Eval.pair N V)) :
    ∃ d < β, ∀ s, Cut β s → ¬ Cut d s → (∃ Q, R u s Q ∧ Mem e Q) →
      Request h g.r b i u e s N → (∀ x, Mem x V → ¬ Mem x (g.y i s)) →
      ¬ Suspended g.r b g.y i u e s → At g.r i u s ∨ Prior g.r i u s := by
  obtain ⟨w, cw, m⟩ := (op.cover (triple e N V)).mp ⟨e, N, V, rfl, sec⟩
  obtain ⟨t, ct, ut, wt⟩ := common_later h (widen le cu) cw
  obtain ⟨d, hd, rfl⟩ := (cut_iff h le_rfl t).mp ct
  refine ⟨d, hd, fun s cs no q req safe go => ?_⟩
  have k : Eligible h μ R s (g.H s) (b s) (o s) (g.Y s) i u (triple e N V) := by
    refine ⟨before ut cs no, cu, op.mono _ _ cs (before wt cs no) _ m, ?_⟩
    simp only [triple, fst_pair, input, output, snd_pair]
    exact ⟨q, mt (g.pending op cs).mp go, (g.correct op cs).mpr req, safe⟩
  rcases (g.step s cs).2 with ⟨_, bad⟩ | ⟨j, v, T, act, elig, first⟩
  · exact (bad _ _ _ k).elim
  obtain ⟨k', M, W, rfl, _⟩ := op.subset cs elig.2.2.1
  have on : At g.r j v s := ⟨k', M, W, cs, act⟩
  rcases priority_compare cu elig.2.1 (first _ _ _ k) with ⟨rfl, rfl⟩ | p
  · exact .inl on
  · exact .inr ⟨j, v, p, on⟩

theorem read_protection (op : Approx (AllOffers h) o) (cs : Cut β s) {p : Obj β}
    (m : Mem p (g.H s)) (q : Protects h i (g.H s) x p) :
    ∃ k t M W, g.r i (block (action (snd p))) k t M W ∧ Mem x W ∧
      Cut μ (block (action (snd p))) := by
  obtain ⟨t, ts, rfl⟩ := (g.history s cs _).mp m
  rw [snd_pair]
  obtain ⟨j, n, _⟩ := q
  rw [snd_pair] at j n
  obtain ⟨v, k, M, W, l⟩ := g.record op (cs.of_mem ts) j
  have c := (g.acts op _ _ _ _ _ _ l).2.1
  simp only [l.2, encode, triple, offer, output, block, fst_pair, snd_pair] at n ⊢
  exact ⟨k, t, M, W, l, n, c⟩

theorem override (op : Approx (AllOffers h) o) (cs : Cut β s) {p : Obj β}
    (m : Mem p (g.H s)) (q : Protects h i (g.H s) x p)
    (assign : if i then Right h (g.H s) x else ¬ Right h (g.H s) x) :
    ∃ j v k t M W, Earlier j v i (block (action (snd p))) ∧ g.r j v k t M W ∧ Mem x W := by
  cases i
  · have no : ¬ Right h (g.H s) x := assign
    by_contra bad
    apply no
    refine ⟨p, m, q, fun w mw f lt => ?_⟩
    obtain ⟨k, t, M, W, l, xw, _⟩ := g.read_protection op cs mw f
    exact bad ⟨_, _, k, t, M, W, .inl lt, l, xw⟩
  · obtain ⟨w, mw, f, first⟩ := (show Right h (g.H s) x from assign)
    obtain ⟨k, t, M, W, l, xw, c⟩ := g.read_protection op cs mw f
    obtain ⟨_, _, _, _, _, _, d⟩ := g.read_protection op cs m q
    refine ⟨_, _, k, t, M, W, ?_, l, xw⟩
    rcases Tame.compare c d with lt | eq | gt
    · exact .inl lt
    · exact .inr ⟨eq, rfl, rfl⟩
    · exact (first p m q gt).elim

theorem injury (ap : Approx A a) (op : Approx (AllOffers h) o)
    (i : Bool) (u e z N V : Obj β) (q : g.r i u e z N V)
    (s : Obj β) (zs : z = s ∨ Mem z s) (safe : ∀ x, Mem x V → ¬ Mem x (g.y i s))
    (t : Obj β) (ct : Cut β t) (st : Mem s t) (hit : ∃ x, Mem x V ∧ Mem x (g.y i t)) :
    ∃ j v k d M W x, Earlier j v i u ∧ g.r j v k d M W ∧ Mem x W ∧ A x ∧
      ¬ Mem x (g.y false s) ∧ ¬ Mem x (g.y true s) := by
  obtain ⟨l, ⟨cl, x, vx, xl⟩, first⟩ :=
    (InvImage.wf (fun p : Obj β => p.val) ZFSet.mem_wf).has_min
      {p | Cut β p ∧ ∃ x, Mem x V ∧ Mem x (g.y i p)} ⟨t, ct, hit⟩
  have live : Live i (g.H l) V := by
    intro x mx prev
    obtain ⟨w, wl, v⟩ := (g.previous cl).mp prev
    exact first w ⟨cl.of_mem wl, x, mx, v⟩ wl
  have cs := ct.of_mem st
  have sl : Mem s l := by
    rcases Tame.compare cs cl with m | eq | m
    · exact m
    · exact (safe x vx (eq.symm ▸ xl)).elim
    · exact (safe x vx ((g.side ap i).mono l s cs m x xl)).elim
  have zl : Mem z l := zs.elim (fun eq => eq.symm ▸ sl)
    (fun m => ((ZFSet.isOrdinal_toZFSet _).mem cl).isTransitive.mem_trans m sl)
  have p : Protects h i (g.H l) x (pair z (g.Y z)) := by
    rw [Protects, snd_pair, q.2]
    refine ⟨⟨encode_ne _ _ _ _, ?_⟩, ?_⟩
    · simp only [encode, triple, fst_pair]
    · simp only [encode, triple, offer, output, snd_pair]
      exact ⟨vx, live⟩
  obtain ⟨ax, assign⟩ := ((g.step l cl).1 i x).mp xl
  obtain ⟨other, dir⟩ := assign.resolve_left (live x vx)
  obtain ⟨j, v, k, d, M, W, earlier, recd, xw⟩ :=
    g.override op cl ((g.history _ cl _).mpr ⟨_, zl, rfl⟩) p dir
  simp only [snd_pair, q.2, block, encode, triple, fst_pair] at earlier
  have no : ¬ Mem x (g.y (!i) s) := fun m => other ((g.previous cl).mpr ⟨s, sl, m⟩)
  refine ⟨j, v, k, d, M, W, x, earlier, recd, xw, ap.subset cl ax, ?_⟩
  cases i
  · exact ⟨safe x vx, no⟩
  · exact ⟨no, safe x vx⟩

end Execution

theorem run_exists (h : IsSuccLimit β) (hc : sigmaOneCof β = β) (le : μ ≤ projectum β)
    {f : Obj β → Obj β} (z : Grouping.Stable h μ R f) (na : Native1 Mem A) (nb : Native1 Mem B) :
    ∃ X r b y, Run h μ R A B X r b y := by
  obtain ⟨a, ap⟩ := approx_exists h hc na
  obtain ⟨b, bp⟩ := approx_exists h hc nb
  obtain ⟨o, op⟩ := approx_exists h hc (allOffers_native h)
  obtain ⟨F, q⟩ := steps_exist h hc le z ap bp op
  obtain ⟨g⟩ := Execution.make hc q
  exact ⟨g.X, g.r, b, g.y, g.part ap, bp, g.side ap, g.native_r, g.idle op, g.unique,
    g.acts op, g.injury ap op, g.progress op (le.trans (projectum_le h))⟩

end OrdinalRecursion.Splitting.Avoid
