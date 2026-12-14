module

public import Friedberg_Muchnik_Ordinal_Recursion.Recursion.NativeStages
public import Friedberg_Muchnik_Ordinal_Recursion.Scale.Prefix

namespace OrdinalRecursion.Scale

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β : Ordinal.{u}} {H : Obj β} {f : Ordinal.{u} → Ordinal.{u}}

def CofinalRows (H : Obj β) : Prop :=
  ∀ b < projectum β, ∃ j < projectumCof β, ∃ t < projectum β, OrdinalEntry H j t ∧ b ≤ t

theorem cofinal_stage (h : IsSuccLimit β) (l : CofBelow β) (lt : sigmaOneCof β < projectumCof β)
    (hf : NativeMap β (projectumCof β) (projectum β) f)
    (cof : ∀ b < projectum β, ∃ j < projectumCof β, b ≤ f j) :
    ∃ H : Obj β, CofinalRows H ∧ ∀ j < projectumCof β, ∀ b < projectum β,
      OrdinalEntry H j b → f j = b := by
  let E := fun (_ z : Obj β) => ∃ x y, Graph (projectumCof β) f x y ∧ z = Eval.pair x y
  have n : Native2 Mem E := by
    have z := @Term.coord (Obj β) 2 1
    have x := Term.last (v := coords (α := Obj β) 2)
    exact ((hf.native.apply x.lift .last).conj
      (.matrix (z.lift.lift.simple.eq (x.lift.simple_pair .last)))).ex.ex
  obtain ⟨F, v⟩ := native_stages h n
  let S := F (zeroObj h)
  have eq (j) (hj : j < projectumCof β) (b) (hb : b < projectum β) :
      (∃ s H, S s H ∧ OrdinalEntry H j b) ↔ f j = b := by
    let x := point h (hj.trans_le hf.dom)
    let y := point h (hb.trans_le hf.cod)
    have e := v.exact_union (zeroObj h) (Eval.pair x y)
    constructor
    · rintro ⟨s, H, t, u⟩
      obtain ⟨a, c, g, he⟩ := e.mpr ⟨s, H, t, (entry_point h _ _).mpr u⟩
      obtain ⟨ex, ey⟩ := Eval.pair_eq.mp he
      subst a c
      obtain ⟨k, _, hx, hy⟩ := g
      have kj : k = j := toZFSet_injective hx
      subst k
      exact toZFSet_injective hy
    · intro he
      obtain ⟨s, H, t, u⟩ := e.mp ⟨x, y, ⟨j, hj, rfl, congrArg Ordinal.toZFSet he⟩, rfl⟩
      exact ⟨s, H, t, (entry_point h _ _).mp u⟩
  by_contra bad
  have hd := l.2.trans (l.proper h)
  have bounded (s H : Obj β) (hs : S s H) : ∃ b, Above H (projectumCof β) b := by
    have no : ¬CofinalRows H :=
      fun co => bad ⟨H, co, fun j hj b hb e => (eq j hj b hb).mp ⟨s, H, hs, e⟩⟩
    obtain ⟨b, hbp, all⟩ : ∃ b < projectum β,
        ∀ j < projectumCof β, ∀ t < projectum β, OrdinalEntry H j t → t < b := by
      by_contra! fail
      exact no (fun b hb => by
        obtain ⟨j, hj, t, ht, e, ge⟩ := fail b hb
        exact ⟨j, hj, t, ht, e, ge⟩)
    exact ⟨max (projectumCof β) b, max_lt l.2 hbp, le_max_left _ _, fun j hj _ t ht e =>
      (all j hj t ht e).trans_le (le_max_right _ _)⟩
  let B := fun s y => ∃ H, S s H ∧ Best H (point h hd) y
  have nb : Native2 Mem B := by
    have t := @Term.coord (Obj β) 2
    exact ((v.native.apply (.param (zeroObj h)) (t 0).lift .last).conj
      (.matrix (bounded_best h l .last (.param (point h hd)) (t 1).lift))).ex
  have total : TotalOn (sigmaOneCof β) B := by
    intro s hs
    obtain ⟨H, ht, uniq⟩ := v.total (zeroObj h) s hs
    obtain ⟨y, he, one⟩ := best_exists h hd (bounded s H ht)
    refine ⟨y, ⟨H, ht, he⟩, ?_⟩
    rintro z ⟨G, gt, e⟩
    have e' := uniq G gt
    subst G
    exact one z e
  obtain ⟨g, hg, graph⟩ := NativeMap.of_relation h (sigmaOneCof_le h) (projectum_le h) nb
    (fun _ _ ⟨_, t, _⟩ => v.domain _ _ _ t) (fun _ _ ⟨_, _, e⟩ => e.1.1) total
  apply lt.not_ge
  refine recCof_min ⟨l.1.le, g, hg, ?_⟩
  intro b hb
  obtain ⟨j, hj, ge⟩ := cof b hb
  obtain ⟨s, H, ht, he⟩ := (eq _ hj _ (hf.maps j hj)).mpr rfl
  obtain ⟨i, hi, rfl⟩ := (cut_iff h (sigmaOneCof_le h) s).mp (v.domain _ _ _ ht)
  have gy := (hg.maps i hi).trans_le hg.cod
  obtain ⟨G, gt, best⟩ := (graph (point h (hi.trans_le (sigmaOneCof_le h))) (point h gy)).mp
    ⟨i, hi, (rfl : i.toZFSet = (point h (hi.trans_le (sigmaOneCof_le h))).val), rfl⟩
  have eqG := (v.total (zeroObj h) _ ((cut_point h _).mpr hi)).unique gt ht
  subst G
  exact ⟨i, hi, ge.trans (((upper_point h _ _).mp best.1).2.2
    j hj hj.le _ (hf.maps j hj) he).le⟩

structure Source (h : IsSuccLimit β) (F : Obj β → Obj β → Prop) : Prop where
  native : Native2 Mem F
  total : TotalOn (projectumCof β) F
  alternative : projectumCof β ≤ sigmaOneCof β ∨ ∃ B, ∀ x H, F x H ↔ H = B
  bounded : ∀ i (hi : i < projectumCof β) H,
    F (point h (hi.trans_le ((projectumCof_le h).trans (projectum_le h)))) H →
    ∃ b, Above H i b
  increases : ∀ i j (hi : i < projectumCof β) (hj : j < projectumCof β), i ≤ j → ∀ H G,
    F (point h (hi.trans_le ((projectumCof_le h).trans (projectum_le h)))) H →
    F (point h (hj.trans_le ((projectumCof_le h).trans (projectum_le h)))) G →
    ∀ k < projectumCof β, k ≤ i → ∀ b < projectum β, OrdinalEntry H k b → OrdinalEntry G k b
  cofinal : ∀ b < projectum β, ∃ i, ∃ hi : i < projectumCof β, ∃ H,
    F (point h (hi.trans_le ((projectumCof_le h).trans (projectum_le h)))) H ∧
    ∃ t < projectum β, OrdinalEntry H i t ∧ b ≤ t

theorem source (h : IsSuccLimit β) (l : CofBelow β) : ∃ F, Source h F := by
  obtain ⟨_, f, hf, cof⟩ := recCof_spec h (projectum_le h)
  rcases le_or_gt (projectumCof β) (sigmaOneCof β) with le | lt
  · obtain ⟨n, t⟩ := short_initial h le hf
    refine ⟨Initial f, n, t, Or.inl le, ?_, ?_, ?_⟩
    · intro i hi H e
      exact prefix_bound h l hf hi (fun j hj _ b hb ev => ((e.row h hi hj hb).mp ev).2)
    · intro i j hi hj le H G eh eg k hk ki b hb e
      exact (eg.row h hj hk hb).mpr ⟨ki.trans le, ((eh.row h hi hk hb).mp e).2⟩
    · intro b hb
      obtain ⟨i, hi, ge⟩ := cof b hb
      obtain ⟨H, e, _⟩ := t (point h (hi.trans_le hf.dom)) ((cut_point h _).mpr hi)
      exact ⟨i, hi, H, e, f i, hf.maps i hi, (e.row h hi hi (hf.maps i hi)).mpr ⟨le_rfl, rfl⟩, ge⟩
  · obtain ⟨B, co, sub⟩ := cofinal_stage h l lt hf cof
    refine ⟨fun _ H => H = B, .matrix (.eq (.coord 1) (.param B)),
      fun _ _ => ⟨B, rfl, fun _ e => e⟩, Or.inr ⟨B, fun _ _ => Iff.rfl⟩, ?_, ?_, ?_⟩
    · rintro i hi _ rfl
      exact prefix_bound h l hf hi (fun j hj _ => sub j hj)
    · rintro i j hi hj le _ _ rfl rfl k hk ki b hb e
      exact e
    · intro b hb
      obtain ⟨i, hi, a, ha, e, le⟩ := co b hb
      exact ⟨i, hi, B, rfl, a, ha, e, le⟩

end

end OrdinalRecursion.Scale
