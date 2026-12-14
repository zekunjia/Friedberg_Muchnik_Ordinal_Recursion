module

public import Friedberg_Muchnik_Ordinal_Recursion.Approximates.Certificate
public import Friedberg_Muchnik_Ordinal_Recursion.Names.Presentation
public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.ShortOrdinal

@[expose] public section

namespace OrdinalRecursion
open Order Ordinal ZFSet

universe u
variable {β δ : Ordinal.{u}} {P B D E : Obj β → Obj β → Prop}
  {f : Ordinal.{u} → Ordinal.{u}}

structure ValueCertificate (P B D : Obj β → Obj β → Prop) : Prop where
  bad : Native2 Mem B
  read : Native2 Mem D
  domain : ∀ x k, ¬ B x k → Cut (projectum β) k
  exists_unique : ∀ x, (∃ y, P x y) → ∃! k, ¬ B x k
  decodes : ∀ x k, ¬ B x k → ∃ y, D k y
  sound : ∀ x k y, ¬ B x k → D k y → P x y

theorem StrictGraph.value_certificate (h : IsSuccLimit β) (l : CofBelow β)
    (n : StrictGraph Mem P) : ∃ B D, ValueCertificate P B D := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  obtain ⟨E, e⟩ := presentation h l.1.le
  obtain ⟨R, r, dom, read⟩ := n.leading h
  obtain ⟨T, t, u, ok⟩ := r.certificateWith h l e.native e.list e.total
  let B := fun x k => ¬ Cut (projectum β) k ∨ ∃ y, E k y ∧ T x y
  let D := fun k y => ∃ i, HeadOf E k i ∧ HeadOf E i y
  have v := @Term.coord (Obj β) 2
  have nb : Native2 Mem B := (SigmaOne.matrix (Bounded.cut h (projectum_le h) (v 1)).neg).disj
    ((e.native.apply (v 1).lift .last).conj (t.apply (v 0).lift .last)).ex
  have eval (x k y) (g : E k y) : ¬ B x k ↔ ¬ T x y := by
    constructor
    · exact fun no yes => no (.inr ⟨_, g, yes⟩)
    · rintro no (out | ⟨z, gz, yes⟩)
      · exact out (e.list.domain _ _ g)
      · exact no (e.list.single k z y gz g ▸ yes)
  have code (x k) (a : ¬ B x k) : Cut (projectum β) k :=
    Classical.byContradiction fun b => a (.inl b)
  refine ⟨B, D, nb, e.native.head.chain e.native.head, code, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw, uw⟩ := u x (dom x hx)
    obtain ⟨i, hi, ui⟩ := e.inverse w
    refine ⟨i, (eval x i w hi).2 hw, ?_⟩
    intro k hk
    obtain ⟨y, hy, _⟩ := e.total k (code x k hk)
    have eq := uw y ((eval _ _ _ hy).1 hk)
    exact ui k (eq ▸ hy)
  · intro x k hk
    obtain ⟨w, gw, _⟩ := e.total k (code x k hk)
    obtain ⟨i, t, y, eq, iy, ry⟩ := ok x w ((eval _ _ _ gw).1 hk)
    obtain ⟨z, u, p, _⟩ := read x y ry
    exact ⟨z, i, ⟨w, t, gw, eq⟩, y, u, iy, p⟩
  · rintro x k y hk ⟨i, ⟨w, z, gw, p⟩, m, t, im, b⟩
    obtain ⟨j, _, w', q, jw, rw⟩ := ok x w ((eval _ _ _ gw).1 hk)
    obtain ⟨rfl, _⟩ := Eval.pair_eq.mp (p.symm.trans q)
    obtain rfl := e.list.single _ _ _ im jw
    obtain ⟨y', s, eq, yes⟩ := read x m rw
    obtain ⟨rfl, _⟩ := Eval.pair_eq.mp (b.symm.trans eq)
    exact yes

namespace ValueCertificate

def Named (δ : Ordinal.{u}) (B : Obj β → Obj β → Prop) (x k : Obj β) : Prop :=
  Cut δ x ∧ ¬ B x k

theorem named_total (c : ValueCertificate P B D) (t : TotalOn δ P) :
    TotalOn δ (Named δ B) := by
  intro x hx
  obtain ⟨k, hk, u⟩ := c.exists_unique x (t _ hx).exists
  exact ⟨k, ⟨hx, hk⟩, fun _ g => u _ g.2⟩

theorem named_error (h : IsSuccLimit β) (b : δ ≤ β) (c : ValueCertificate P B D) :
    Native2 Mem (fun x k => ¬ Named δ B x k) := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  have t := Bounded.cut h b (@Term.coord (Obj β) 2 0)
  refine ((SigmaOne.matrix t.neg).disj c.bad).congr ?_
  intro w
  simp only [Named, not_and_or, not_not]

theorem named_native (h : IsSuccLimit β) (l : CofBelow β) (hd : δ < kappa β)
    (c : ValueCertificate P B D) (t : TotalOn δ P) : Native2 Mem (Named δ B) :=
  short_negative h l hd (fun _ _ u => u.1) (fun _ _ g => c.domain _ _ g.2)
    (c.named_total t) (c.named_error h ((short_cut h hd).le.trans (projectum_le h)))

end ValueCertificate

theorem StrictGraph.short_native (h : IsSuccLimit β) (l : CofBelow β) (hd : δ < kappa β)
    (p : StrictGraph Mem P) (t : TotalOn δ P) : Native2 Mem (fun x y => Cut δ x ∧ P x y) := by
  obtain ⟨B, D, c⟩ := p.value_certificate h l
  refine SigmaOne.congr ((c.named_native h l hd t).chain c.read) ?_
  intro w
  constructor
  · rintro ⟨k, ⟨hx, hk⟩, d⟩
    exact ⟨hx, c.sound _ _ _ hk d⟩
  · rintro ⟨hx, hp⟩
    obtain ⟨k, r, _⟩ := c.exists_unique _ ⟨_, hp⟩
    obtain ⟨y, d⟩ := c.decodes _ _ r
    exact ⟨k, ⟨hx, r⟩, (t _ hx).unique (c.sound _ _ _ r d) hp ▸ d⟩

theorem StrictMap.total (h : IsSuccLimit β) {γ : Ordinal.{u}} (g : StrictMap β δ γ f) :
    TotalOn δ (@Graph β δ f) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := (cut_iff h g.dom x).mp hx
  refine ⟨point h ((g.maps i hi).trans_le g.cod), ⟨i, hi, rfl, rfl⟩, ?_⟩
  rintro y ⟨j, _, eq, t⟩
  have e : j = i := toZFSet_injective eq
  subst j
  exact Subtype.ext t.symm

theorem StrictMap.internal_short (h : IsSuccLimit β) (l : CofBelow β)
    (hd : δ < kappa β) (g : StrictMap β δ (projectum β) f) :
    InternalMap β δ (projectum β) f := by
  refine NativeMap.internal_short h l hd ⟨g.dom, g.cod, g.maps, ?_⟩
  refine SigmaOne.congr (g.strict.short_native h l hd (g.total h)) ?_
  intro w
  refine ⟨And.right, fun q => ⟨?_, q⟩⟩
  obtain ⟨i, hi, e, _⟩ := q
  exact mem_toZFSet_iff.2 ⟨i, hi, e⟩

theorem StrictGraph.internal_names (h : IsSuccLimit β) (l : CofBelow β) (hd : δ < kappa β)
    (p : StrictGraph Mem P) (t : TotalOn δ P) (e : Presentation E) :
    ∃ f, InternalMap β δ (projectum β) f ∧
      ∀ x k, Graph δ f x k ↔ Cut δ x ∧ ∃ y, P x y ∧ E k y := by
  let : Nonempty (Obj β) := ⟨(ops h).empty⟩
  let R := fun x k => Cut δ x ∧ ∃ y, P x y ∧ E k y
  have b := (short_cut h hd).le.trans (projectum_le h)
  have z := @Term.coord (Obj β) 2
  have s : StrictGraph Mem R :=
    (SigmaOne.strict (.matrix (Bounded.cut h b (z 0)))).conj
      ((p.apply (z 0).lift .last).conj (e.native.apply (z 1).lift .last).strict).ex
  have cod : ∀ x k, R x k → Cut (projectum β) k := by
    rintro x k ⟨_, y, _, a⟩
    exact e.list.domain _ _ a
  have u : TotalOn δ R := by
    intro x hx
    obtain ⟨y, hy, _⟩ := t _ hx
    obtain ⟨k, hk, uk⟩ := e.inverse y
    refine ⟨k, ⟨hx, y, hy, hk⟩, ?_⟩
    rintro m ⟨_, w, hw, ew⟩
    exact uk _ ((t _ hx).unique hw hy ▸ ew)
  obtain ⟨f, m, g⟩ := graph_of_total h b (projectum_le h) (fun _ _ r => r.1) cod u
  have a : StrictMap β δ (projectum β) f := ⟨b, projectum_le h, m, g ▸ s⟩
  exact ⟨f, a.internal_short h l hd, fun x k => (congrFun (congrFun g x) k).symm.to_iff⟩

end OrdinalRecursion
