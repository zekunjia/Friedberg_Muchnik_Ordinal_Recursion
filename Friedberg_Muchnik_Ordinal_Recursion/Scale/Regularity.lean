module

public import Friedberg_Muchnik_Ordinal_Recursion.Scale.Source

namespace OrdinalRecursion

@[expose] public section

open Ordinal Order ZFSet

universe u
variable {β : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}

namespace Scale

structure Envelope (β : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) : Prop where
  native : NativeMap β (projectumCof β) (projectum β) f
  alternative : projectumCof β ≤ sigmaOneCof β ∨ InternalMap β (projectumCof β) (projectum β) f
  mono : MonotoneOn f (Set.Iio (projectumCof β))
  lower : ∀ i < projectumCof β, projectumCof β ≤ f i
  cofinal : ∀ b < projectum β, ∃ i < projectumCof β, b ≤ f i

theorem envelope (h : IsSuccLimit β) (l : CofBelow β) : ∃ f, Envelope β f := by
  obtain ⟨F, s⟩ := source h l
  have hp := l.proper h
  have hd := l.2.trans hp
  let E := fun x y => Cut (projectumCof β) x ∧ ∃ H, F x H ∧ Best H x y
  have n : Native2 Mem E := by
    have q := @Term.coord (Obj β) 2
    exact (SigmaOne.matrix (Bounded.cut h hd.le (q 0))).conj
      (((s.native.apply (q 0).lift .last).conj
        (.matrix (bounded_best h l .last (q 0).lift (q 1).lift))).ex)
  have t : TotalOn (projectumCof β) E := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := (cut_iff h hd.le x).mp hx
    obtain ⟨H, e, one⟩ := s.total _ hx
    obtain ⟨y, best, uniq⟩ := best_exists h (hi.trans hd) (s.bounded i hi H e)
    refine ⟨y, ⟨hx, H, e, best⟩, ?_⟩
    rintro z ⟨_, G, g, u⟩
    have eq := one G g
    subst G
    exact uniq z u
  obtain ⟨f, hf, eq⟩ := NativeMap.of_relation h hd.le hp.le n
    (fun _ _ e => e.1) (fun _ _ ⟨_, _, _, t⟩ => t.1.1) t
  have value (i) (hi : i < projectumCof β) :
      ∃ H, F (point h (hi.trans hd)) H ∧
        Best H (point h (hi.trans hd)) (point h ((hf.maps i hi).trans hp)) :=
    ((eq (point h (hi.trans hd)) (point h ((hf.maps i hi).trans hp))).mp
      ⟨i, hi, rfl, rfl⟩).2
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rcases s.alternative with le | ⟨B, constant⟩
    · exact Or.inl le
    apply Or.inr
    apply InternalMap.of_bounded h hd hp hf.maps
    intro Γ v x y hx hy
    apply ((Bounded.cut h hd.le hx).conj (bounded_best h l (.param B) hx hy)).congr
    intro w
    rw [eq]
    constructor
    · exact fun e => ⟨e.1, B, (constant _ _).mpr rfl, e.2⟩
    · rintro ⟨cx, H, t, best⟩
      have e := (constant _ _).mp t
      exact ⟨cx, e ▸ best⟩
  · intro i hi j hj le
    obtain ⟨H, e, a⟩ := value i hi
    obtain ⟨G, g, b⟩ := value j hj
    obtain ⟨p, q, bound⟩ := (upper_point h _ _).mp b.1
    exact a.least h _ _ ⟨p, q, fun k hk lt z hz u =>
      bound k hk (lt.trans le) z hz (s.increases i j hi hj le H G e g k hk lt z hz u)⟩
  · intro i hi
    obtain ⟨_, _, a⟩ := value i hi
    exact ((upper_point h _ _).mp a.1).2.1
  · intro b hb
    obtain ⟨i, hi, H, e, t, ht, u, le⟩ := s.cofinal b hb
    obtain ⟨G, g, a⟩ := value i hi
    have same := (s.total _ ((cut_point h _).mpr hi)).unique g e
    subst G
    exact ⟨i, hi, le.trans (((upper_point h _ _).mp a.1).2.2 i hi le_rfl t ht u).le⟩

end Scale

structure RegularScale (β : Ordinal.{u}) (T : Ordinal.{u} → Ordinal.{u}) : Prop where
  native : NativeMap β (projectumCof β) (projectum β) T
  mono : MonotoneOn T (Set.Iio (projectumCof β))
  cofinal : ∀ b < projectum β, ∃ i < projectumCof β, b ≤ T i
  lower : ∀ i < projectumCof β, max (max (sigmaOneCof β) (projectumCof β)) ω < T i
  cardinal : ∀ i < projectumCof β, MCardinal β (T i)
  regular : ∀ i < projectumCof β, NativeRegular β (T i)
  prefixes : Native2 (@Mem β) (Scale.Initial T)
  total : TotalOn (projectumCof β) (@Scale.Initial β T)

theorem CofBelow.scale (h : IsSuccLimit β) (l : CofBelow β) : ∃ T, RegularScale β T := by
  obtain ⟨f, v⟩ := Scale.envelope h l
  let T := nextCardinalBound β ∘ f
  have lower (i) (hi : i < projectumCof β) : max (max (f i) (sigmaOneCof β)) ω < T i :=
    (l.cardinalBound_spec h (v.native.maps i hi)).1.trans
      (l.nextCardinalBound_spec h (v.native.maps i hi)).1
  have nt : NativeMap β (projectumCof β) (projectum β) T :=
    (l.nextCardinalBound_internal h).native.comp h v.native
  have alt : projectumCof β ≤ sigmaOneCof β ∨ InternalMap β (projectumCof β) (projectum β) T :=
    v.alternative.imp_right fun hf => (l.nextCardinalBound_internal h).comp h hf
  obtain ⟨n, tot⟩ := Scale.initials h nt alt
  refine ⟨T, nt, ?_, ?_, ?_, ?_, ?_, n, tot⟩
  · exact fun _ hi _ hj le => l.nextCardinalBound_mono h (v.mono hi hj le) (v.native.maps _ hj)
  · intro b hb
    obtain ⟨i, hi, le⟩ := v.cofinal b hb
    exact ⟨i, hi, le.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (lower i hi).le))⟩
  · intro i hi
    apply lt_of_le_of_lt _ (lower i hi)
    exact max_le_max (max_le (le_max_right _ _) ((v.lower i hi).trans (le_max_left _ _))) le_rfl
  · exact fun i hi => (l.nextCardinalBound_spec h (v.native.maps i hi)).2.2.2
  · exact fun i hi => l.nextCardinalBound_regular h (v.native.maps i hi)

theorem RegularScale.projectumCof_regular (h : IsSuccLimit β) (v : RegularScale β f) :
    NativeRegular β (projectumCof β) := by
  intro δ hd g hg
  by_contra bad
  apply hd.not_ge
  refine recCof_min ⟨hd.le.trans (projectumCof_le h), f ∘ g, v.native.comp h hg, ?_⟩
  intro b hb
  obtain ⟨i, hi, ge⟩ := v.cofinal b hb
  obtain ⟨j, hj, le⟩ : ∃ j < δ, i ≤ g j := by
    by_contra no
    exact bad ⟨i, hi, fun j hj => lt_of_not_ge fun t => no ⟨j, hj, t⟩⟩
  exact ⟨j, hj, ge.trans (v.mono hi (hg.maps _ hj) le)⟩

theorem CofBelow.projectumCof_regular (h : IsSuccLimit β) (l : CofBelow β) :
    NativeRegular β (projectumCof β) := by
  obtain ⟨_, s⟩ := l.scale h
  exact s.projectumCof_regular h

end

end OrdinalRecursion
