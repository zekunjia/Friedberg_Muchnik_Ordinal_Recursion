module

public import Friedberg_Muchnik_Ordinal_Recursion.OrderType.Cardinal
public import Friedberg_Muchnik_Ordinal_Recursion.Scale.Bounds
public import Friedberg_Muchnik_Ordinal_Recursion.Single.Spec

namespace OrdinalRecursion.Single

@[expose] public section

open Ordinal Order ZFSet Addresses OrderType

universe u
variable {β κ : Ordinal.{u}} {h : IsSuccLimit β} {E : Obj β → Obj β → Prop}
  {L : ObjRel4 β} {z data i W ν B j b t a s : Obj β}
  {Γ : Type (u + 1)} {v : Scope Γ (Obj β)} {x y u w : Γ → Obj β}

theorem _root_.OrdinalRecursion.TripleAt.cuts (ok : ListOK ν B) (m : TripleAt B j b t) :
    Mem j ν ∧ Cut (projectum β) b ∧ Cut (sigmaOneCof β) t := by
  obtain ⟨r, hr, x, hx, u, hu, eq⟩ := ok.2.1 _ m
  obtain ⟨rfl, g⟩ := Eval.pair_eq.mp eq
  obtain ⟨rfl, rfl⟩ := Eval.pair_eq.mp g
  exact ⟨hr, hx, hu⟩

theorem _root_.OrdinalRecursion.TripleAt.unique (ok : ListOK ν B)
    (m : TripleAt B j b t) (n : TripleAt B j a s) :
    b = a ∧ t = s := by
  obtain ⟨hj, hb, ht⟩ := m.cuts ok
  obtain ⟨_, ha, hs⟩ := n.cuts ok
  exact ok.2.2.2 j hj b hb t ht a ha s hs m n

theorem below_domain (h : IsSuccLimit β) (l : CofBelow β) (hk : κ ≤ projectum β)
    (sub : ∀ x, Mem x W → Domain h κ x) : Below W :=
  fun _ m => within h l hk (sub (objOfMem (y := W) m) m)

theorem not_full_iff (h : IsSuccLimit β) (l : CofBelow β) (sub : Below W) :
    ¬FullSupport (projectum β) W ↔ ¬LongEnough W (point h (l.proper h)) := by
  rw [fullSupport_iff h l sub, longEnough_iff h l]
  exact not_congr ⟨fun e => e.ge, fun t => le_antisymm (length_le h l W) t⟩

theorem bounded_witnesses (h : IsSuccLimit β) {δ : Ordinal.{u}} (hd : δ < projectumCof β)
    {A : Obj β → Obj β → Prop} (n : Native2 Mem A)
    (dom : ∀ j a, A j a → Cut δ j) (cod : ∀ j a, A j a → Cut (projectum β) a)
    (tot : ∀ j, Cut δ j → ∃ a, A j a) :
    ∃ a, Cut (projectum β) a ∧ ∀ j, Cut δ j → ∃ b, A j b ∧ Mem b a := by
  obtain ⟨F, nf, sub, all⟩ := uniformization h A n
  have le := hd.le.trans (projectumCof_le h)
  have hp := projectum_le h
  obtain ⟨f, hf, ef⟩ := NativeMap.of_relation h (le.trans hp) hp nf
    (fun x y e => dom _ _ (sub x y e)) (fun x y e => cod _ _ (sub x y e))
    (fun j hj => all j (tot j hj))
  obtain ⟨r, hr, bd⟩ : ∃ r < projectum β, ∀ i < δ, f i < r := by
    by_contra no
    apply hd.not_ge
    refine recCof_min ⟨le, f, hf, ?_⟩
    intro r hr
    by_contra bad
    exact no ⟨r, hr, fun i hi => lt_of_not_ge (fun ge => bad ⟨i, hi, ge⟩)⟩
  refine ⟨point h (hr.trans_le hp), (cut_point h _).mpr hr, ?_⟩
  intro j hj
  obtain ⟨k, hk, rfl⟩ := (cut_iff h hf.dom j).mp hj
  exact ⟨point h ((hf.maps k hk).trans_le hp), sub _ _ ((ef _ _).mp ⟨k, hk, rfl, rfl⟩),
    (point_mem h _ _).mpr (bd k hk)⟩

theorem Legal.short (h : IsSuccLimit β) (l : CofBelow β) (hk : κ < projectum β) (e : Presentation E)
    (live : Live h κ L) (ok : RequestOK h κ i W ν B) (hν : Cut (kappa β) ν)
    (small : ∀ j b t U X, Mem j ν → TripleAt B j b t → E b U → L z i t X →
      ¬FullSupport (projectum β) (meet (meet W U) X)) :
    Legal h κ E L z (Eval.quintuple data i W ν B) := by
  obtain ⟨δ, hδ, rfl⟩ := (cut_iff h ((kappa_spec h).1.trans (projectum_le h)) ν).mp hν
  have hd := hδ.trans_le (kappa_le h)
  have hp := l.proper h
  let A := fun j a => Cut δ j ∧ Cut (projectum β) a ∧ ∃ b t U X,
    TripleAt B j b t ∧ E b U ∧ L z i t X ∧ ¬LongEnough (meet (meet W U) X) a
  have n : Native2 Mem A := by
    have c := @Term.coord (Obj β) 2
    have b := Term.last (v := coords (α := Obj β) 2)
    have t := Term.last (v := Bind (coords (α := Obj β) 2))
    have u := Term.last (v := Bind (Bind (coords (α := Obj β) 2)))
    have slot := bounded_tripleAt (.param B) (c 0).lift.lift.lift.lift b.lift.lift.lift t.lift.lift
    have large := Simple.longEnough h l
      (((Term.param W).simple.meet u.lift.simple).meet Term.last.simple)
        (c 1).lift.lift.lift.lift.simple
    have stage := live.native.apply (.param z) (.param i) t.lift.lift Term.last
    have g := (SigmaOne.matrix slot).conj ((e.native.apply b.lift.lift.lift u.lift).conj
      (stage.conj (SigmaOne.matrix large.neg)))
    exact (SigmaOne.matrix
        (Bounded.cut h (hd.le.trans ((projectumCof_le h).trans hp.le)) (c 0))).conj
      ((SigmaOne.matrix (Bounded.cut h hp.le (c 1))).conj g.ex.ex.ex.ex)
  have total : ∀ j, Cut δ j → ∃ a, A j a := by
    intro j hj
    obtain ⟨b, hb, t, ht, m⟩ := ok.2.2.2.2.1 j hj
    obtain ⟨U, eu, _⟩ := e.total b hb
    obtain ⟨X, r, _⟩ := live.total z i t ht
    let Y := meet (meet W U) X
    have sub : Below Y := below_domain h l hk.le
      (fun _ g => ok.2.1 _ (mem_meet.mp (mem_meet.mp g).1).1)
    have ne := (fullSupport_iff h l sub).not.mp (small j b t U X hj m eu r)
    have lt := (projectum_limit h).succ_lt ((length_le h l Y).lt_of_ne ne)
    exact ⟨point h (lt.trans hp), hj, (cut_point h _).mpr lt, b, t, U, X, m, eu, r,
      (longEnough_iff h l _).not.mpr (not_le.mpr (lt_succ _))⟩
  obtain ⟨a, ha, all⟩ := bounded_witnesses h hd n (fun _ _ m => m.1) (fun _ _ m => m.2.1) total
  refine ⟨a, .inr ⟨data, i, W, _, B, rfl, ok, ha, ?_⟩⟩
  intro j b t U X hj m eu r g
  obtain ⟨b', ⟨_, _, a', t', V, Y, m', ev, p, fail⟩, lt⟩ := all j hj
  obtain ⟨rfl, rfl⟩ := m.unique ok.2.2 m'
  obtain rfl := e.list.single _ _ _ eu ev
  obtain rfl := (live.total z i t (live.time _ _ _ _ r)).unique r p
  exact fail (fun x hx => g x (((isOrdinal_toZFSet _).mem ha).isTransitive.mem_trans hx lt))

end

end OrdinalRecursion.Single
