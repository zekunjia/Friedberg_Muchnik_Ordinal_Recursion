module

public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.CertifiedHistory
public import Friedberg_Muchnik_Ordinal_Recursion.Splitting.LowSelect

@[expose] public section

namespace OrdinalRecursion.Splitting.Transfinite

open Order Ordinal Decision NativeRun High Eval

universe u
variable {β δ : Ordinal.{u}} {P : Obj β → Obj β → Prop} {D : Obj β}

theorem bounded_of_total (h : IsSuccLimit β) (a : δ < kappa β)
    (n : StrictGraph Mem P) (t : TotalOn δ P)
    (c : ∀ x y, Cut δ x → P x y → Cut (projectum β) y) :
    ∃ η < projectum β, ∀ x y, Cut δ x → P x y → Cut η y := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have b := (short_cut h a).le.trans (projectum_le h)
  let F x y := Cut δ x ∧ P x y
  have g : StrictGraph Mem F :=
    (SigmaOne.matrix (Bounded.cut h b (@Term.coord (Obj β) 2 0))).strict.conj n
  have u : TotalOn δ F := by
    intro x d
    obtain ⟨y, e, s⟩ := t x d
    exact ⟨y, ⟨d, e⟩, fun _ p => s _ p.2⟩
  obtain ⟨f, m, e⟩ := graph_of_total h b (projectum_le h) (fun _ _ p => p.1)
    (fun x y p => c x y p.1 p.2) u
  have k : StrictMap β δ (projectum β) f := ⟨b, projectum_le h, m, e ▸ g⟩
  obtain ⟨η, l, s⟩ := k.bounded h a
  refine ⟨η, l, fun x y d p => ?_⟩
  have q : F x y := ⟨d, p⟩
  rw [e] at q
  obtain ⟨i, hi, _, v⟩ := q
  exact mem_toZFSet_iff.2 ⟨_, s i hi, v⟩

theorem short_negative (h : IsSuccLimit β) (a : δ < kappa β)
    (n : Native2 Mem (fun x y => ¬ P x y)) (t : TotalOn δ P) :
    Native2 Mem (fun x y => Cut δ x ∧ P x y) := by
  let _ : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨j, e, inj, cod⟩ := projectum_embedding h
  let F x k := ∃ w, P x w ∧ j w = k
  have c := @Term.coord (Obj β) 2
  have nf : StrictGraph Mem F := by
    have p : StrictGraph Mem P := (SigmaTwo.rejection n).congr fun _ => not_not
    exact ((p.apply (c 0).lift .last).conj (e.apply .last (c 1).lift).strict).ex
  have u : TotalOn δ F := by
    intro x d
    obtain ⟨w, p, s⟩ := t x d
    refine ⟨j w, ⟨w, p, rfl⟩, ?_⟩
    rintro k ⟨v, q, rfl⟩
    exact congrArg j (s _ q)
  obtain ⟨η, l, m⟩ := bounded_of_total h a nf u (by
    rintro x k _ ⟨w, _, rfl⟩
    exact cod w)
  let Q x k := ∃ w, ¬ P x w ∧ j w = k
  have nq : Native2 Mem Q := ((n.apply (c 0).lift .last).conj (e.apply .last (c 1).lift)).ex
  have d := short_cut h a
  have err := (high_ordinal_trace h).bounded_binary h d l nq (c 0).lift .last
  have dx := Bounded.cut h (d.le.trans (projectum_le h)) (c 0).lift
  have dy := Bounded.cut h (l.le.trans (projectum_le h)) (Term.last (v := coords 2))
  refine ((e.apply (c 1).lift .last).conj
    (SigmaOne.matrix (dx.conj (dy.conj err.neg)))).ex.congr ?_
  intro w
  constructor
  · rintro ⟨k, eq, x, y, r⟩
    exact ⟨x, Classical.byContradiction fun no => r ⟨x, y, _, no, eq⟩⟩
  · rintro ⟨x, p⟩
    refine ⟨_, rfl, x, m _ _ x ⟨_, p, rfl⟩, ?_⟩
    rintro ⟨_, _, v, no, q⟩
    exact no (inj q ▸ p)

theorem short_native (h : IsSuccLimit β) (a : δ < kappa β)
    (n : StrictGraph Mem P) (t : TotalOn δ P) :
    Native2 Mem (fun x y => Cut δ x ∧ P x y) := by
  obtain ⟨W, r, d, s⟩ := strict_select h n
  have u : TotalOn δ W := fun x c => s x (t x c).exists
  have q := short_negative h a r u
  have c := @Term.coord (Obj β) 2
  have eq := (simple_fst Term.last.simple).eq (c 1).lift.simple
  refine ((q.apply (c 0).lift .last).conj (.matrix eq)).ex.congr ?_
  intro w
  constructor
  · rintro ⟨v, ⟨x, g⟩, e⟩
    change fst v = w 1 at e
    exact ⟨x, e ▸ d _ _ g⟩
  · rintro ⟨x, p⟩
    obtain ⟨v, g, _⟩ := u _ x
    exact ⟨v, ⟨x, g⟩, (t _ x).unique (d _ _ g) p⟩

theorem short_exact (h : IsSuccLimit β) (a : δ < kappa β)
    (n : StrictGraph Mem P) (t : TotalOn δ P) (d : D.val = δ.toZFSet)
    (b : δ < sigmaOneCof β ∨ ∀ x y, Cut δ x → P x y → Cut (projectum β) y) :
    ∃! G, ExactGraph P D G := by
  have mem (x : Obj β) : Mem x D ↔ Cut δ x := by unfold Mem Cut; rw [d]
  have np := short_native h a n t
  suffices ∃ G, ExactGraph P D G by
    obtain ⟨G, g⟩ := this
    exact ⟨G, g, fun _ f => exactGraph_unique f g⟩
  rcases b with b|b
  · obtain ⟨G, g, _⟩ := proper_restriction h b np D d (by
      intro x m
      obtain ⟨y, p, s⟩ := t x ((mem x).1 m)
      exact ⟨y, ⟨(mem x).1 m, p⟩, fun _ q => s _ q.2⟩)
    refine ⟨G, fun z => (g z).trans ?_⟩
    exact ⟨fun ⟨x, e, y, p, r⟩ => ⟨x, e, y, p.2, r⟩,
      fun ⟨x, e, y, p, r⟩ => ⟨x, e, y, ⟨(mem x).1 e, p⟩, r⟩⟩
  obtain ⟨η, l, u⟩ := bounded_of_total h a n t b
  let B := point h (l.trans_le (projectum_le h))
  let Q (z : Obj β) := ∃ x, Mem x D ∧ ∃ y, Mem y B ∧ z = pair x y ∧ P x y
  have bq : Bounded Mem (coords 1) (fun w => Q (w 0)) := by
    have z := @Term.coord (Obj β) 1 0
    have x := Term.last (v := coords (α := Obj β) 1)
    have y := Term.last (v := Bind (coords (α := Obj β) 1))
    have k := (high_ordinal_trace h).bounded_binary h (short_cut h a) l np x.lift y
    have e := z.lift.lift.simple.eq (simple_pair x.lift.simple y.simple)
    apply ((Term.param D).simple.bex ((Term.param B).simple.bex (e.conj k))).congr
    intro w
    exact ⟨fun ⟨x, m, y, v, q, r⟩ => ⟨x, m, y, v, q, r.2.2.2⟩,
      fun ⟨x, m, y, v, q, r⟩ => ⟨x, m, y, v, q, (mem x).1 m, v, (mem x).1 m, r⟩⟩
  obtain ⟨G, g⟩ := Bounded.separate (p := Q) bq (productObj D B)
  refine ⟨G, fun z => (g z).trans ?_⟩
  constructor
  · rintro ⟨_, x, m, y, _, q, p⟩
    exact ⟨x, m, y, p, q⟩
  · rintro ⟨x, m, y, p, q⟩
    have v : Mem y B := u x y ((mem x).1 m) p
    exact ⟨productObj_iff.2 ⟨x, y, q, m, v⟩, x, m, y, v, q, p⟩

theorem short_graph (h : IsSuccLimit β) (d : Cut (kappa β) D)
    (n : StrictGraph Mem P) (t : FunctionalOn P D)
    (b : Cut (sigmaOneCof β) D ∨ ∀ x y, Mem x D → P x y → Cut (projectum β) y) :
    ∃ G, Shape D G ∧ ∀ x, Mem x D → ∃ y, RowAt G x y ∧ P x y := by
  obtain ⟨δ, a, e⟩ := mem_toZFSet_iff.1 d
  have m (x : Obj β) : Mem x D ↔ Cut δ x := by unfold Mem Cut; rw [e]
  have u : TotalOn δ P := fun x c => t x ((m x).2 c)
  obtain ⟨G, g, _⟩ := short_exact h a n u e.symm (b.imp (fun l => by
    have s : δ.toZFSet ∈ (sigmaOneCof β).toZFSet := by rw [e]; exact l
    exact toZFSet_mem_toZFSet_iff.1 s) fun v x y a => v x y ((m x).2 a))
  refine ⟨G, ⟨OmegaRun.bound G, ?_, ?_⟩, fun x hx => ?_⟩
  · intro r hr
    obtain ⟨x, hx, y, _, rfl⟩ := (g r).1 hr
    exact ⟨x, hx, y, OmegaRun.bound_contains hr, rfl⟩
  · intro x hx y _ z _ r q
    exact (t x hx).unique ((Scale.exact_row g).1 r).2 ((Scale.exact_row g).1 q).2
  · obtain ⟨y, p, _⟩ := t x hx
    exact ⟨y, (Scale.exact_row g).2 ⟨hx, p⟩, p⟩

end OrdinalRecursion.Splitting.Transfinite
